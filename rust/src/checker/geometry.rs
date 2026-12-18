//! Strict typed JSON checker for `symmetry`, `transport`, and `abstraction`
//! claims (including toggleable space presets, stencil presets, and per-site overrides).

use crate::kernel::bigint::BigInt;
use crate::kernel::error::{ErrorCode, KernelError};
use crate::kernel::estimate::Bound;
use crate::kernel::finset::Set;
use crate::kernel::grain::{Grain, SiteId};
use crate::kernel::measure::Form;
use crate::kernel::order::Order;
use crate::kernel::projection::Projection;
use crate::kernel::relation::Rel;
use crate::kernel::scalar::Z;
use crate::library::abstraction::{
    alexandrov_profile, decimate, order_volume_count, verify_vertex_transitive, CoarsenCert,
    CoarsenMode, CongruenceCert, FiniteMachine, NondetQuotient,
};
use crate::library::rat::Rat;
use crate::library::symmetry::{
    presets, GrainMatrix, SiteSpec, Space, SymCert, SymKind, TransportCert, TransportEdge,
};
use crate::FormatError;

use super::json::J;

/// Outcome of a `symmetry` / `transport` / `abstraction` check.
#[derive(Debug)]
pub enum GeomErr {
    /// Malformed JSON shape or field (`format_error`, exit 2).
    Format(FormatError),
    /// Kernel rejection carrying a typed `ErrorCode` (`reject`, exit 0).
    Kernel(KernelError),
    /// Exact computed value disagreed with `expect` (`reject`, exit 0).
    Mismatch(String),
    /// Declared work/size cap exceeded (`skip`, exit 3).
    Skip(String),
}

impl From<KernelError> for GeomErr {
    fn from(e: KernelError) -> Self {
        GeomErr::Kernel(e)
    }
}

type R<T> = Result<T, GeomErr>;

const MAX_PRESET_SITES: usize = 256;
const MAX_ABSTRACTION_CODOMAIN: usize = 256;
const MAX_ABSTRACTION_DOMAIN: usize = 4096;

fn fmt_err<T>(m: impl Into<String>) -> R<T> {
    Err(GeomErr::Format(FormatError::new(m)))
}

fn mism<T>(m: impl Into<String>) -> R<T> {
    Err(GeomErr::Mismatch(m.into()))
}

fn closed(j: &J, allowed: &[&str], ctx: &str) -> R<()> {
    let Some(kv) = j.as_obj() else {
        return fmt_err(format!("{ctx} must be a JSON object"));
    };
    for (k, _) in kv {
        if !allowed.contains(&k.as_str()) {
            return fmt_err(format!("unknown field '{k}' in {ctx}"));
        }
    }
    Ok(())
}

fn req<'a>(j: &'a J, k: &str, ctx: &str) -> R<&'a J> {
    j.get(k)
        .ok_or_else(|| GeomErr::Format(FormatError::new(format!("missing required field '{k}' in {ctx}"))))
}

fn arr<'a>(j: &'a J, what: &str) -> R<&'a [J]> {
    j.as_arr()
        .ok_or_else(|| GeomErr::Format(FormatError::new(format!("{what} must be an array"))))
}

fn str_req<'a>(j: &'a J, what: &str) -> R<&'a str> {
    j.as_str()
        .ok_or_else(|| GeomErr::Format(FormatError::new(format!("{what} must be a string"))))
}

fn idx(j: &J, what: &str) -> R<usize> {
    j.as_usize()
        .ok_or_else(|| GeomErr::Format(FormatError::new(format!("{what} must be a non-negative integer"))))
}

fn pos_idx(j: &J, what: &str) -> R<usize> {
    let v = idx(j, what)?;
    if v == 0 {
        return fmt_err(format!("{what} must be >= 1"));
    }
    Ok(v)
}

fn big(s: &str) -> R<BigInt> {
    BigInt::from_decimal(s).map_err(|_| GeomErr::Format(FormatError::new(format!("invalid integer '{s}'"))))
}

fn rat_str(s: &str) -> R<Rat> {
    let t = s.trim();
    if let Some((a, b)) = t.split_once('/') {
        let b_trim = b.trim();
        if b_trim.starts_with(['+', '-']) {
            return fmt_err(format!("invalid rational '{s}': denominator must be positive"));
        }
        let num = big(a.trim())?;
        let den = big(b_trim)?;
        if den.is_zero() || den.is_neg() {
            return fmt_err(format!("invalid rational '{s}': denominator must be positive"));
        }
        Ok(Rat::ratio_big(num, den)?)
    } else {
        Ok(Rat::from_bigint(big(t)?))
    }
}

fn rat(j: &J) -> R<Rat> {
    match j {
        J::Num(s) if !s.contains(['.', 'e', 'E']) => rat_str(s),
        J::Str(s) => rat_str(s),
        _ => fmt_err("expected integer or 'p/q' rational"),
    }
}

fn parse_grain_fmt(s: &str, what: &str) -> R<Grain> {
    Grain::parse(s).map_err(|e| GeomErr::Format(FormatError::new(format!("invalid grain in {what} ('{s}'): {e}"))))
}

fn is_integer_rat(r: Rat) -> bool {
    r.den_big() == BigInt::ONE
}

fn grained(j: &J) -> R<(Rat, Option<Grain>)> {
    match j {
        J::Num(s) if s == "0" => Ok((Rat::ZERO, None)),
        J::Str(s) if s.trim() == "0" => Ok((Rat::ZERO, None)),
        J::Str(s) => {
            let Some((val_s, g_s)) = s.split_once('@') else {
                return fmt_err(format!("grained entry '{s}' must be 0 or 'val@grain'"));
            };
            let v = rat_str(val_s)?;
            let g = parse_grain_fmt(g_s, "grained entry")?;
            Ok((v, Some(g)))
        }
        J::Obj(_) => {
            closed(j, &["val", "grain"], "grained rational")?;
            let v = rat(req(j, "val", "grained rational")?)?;
            let g = parse_grain_fmt(str_req(req(j, "grain", "grained rational")?, "grain")?, "grained rational")?;
            Ok((v, Some(g)))
        }
        _ => fmt_err("grained entry must be 0, 'val@grain', or {val, grain}"),
    }
}

fn grain_list(j: &J, ctx: &str) -> R<Vec<Grain>> {
    let xs = arr(j, ctx)?;
    if xs.is_empty() {
        return fmt_err(format!("{ctx}: empty grain list"));
    }
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        out.push(parse_grain_fmt(str_req(x, ctx)?, ctx)?);
    }
    Ok(out)
}

fn gmatrix(j: &J, rows: &[Grain], cols: &[Grain]) -> R<GrainMatrix> {
    let outer = arr(j, "matrix")?;
    let mut entries = Vec::with_capacity(outer.len());
    for row in outer {
        let ra = arr(row, "matrix row")?;
        let mut r = Vec::with_capacity(ra.len());
        for e in ra {
            r.push(grained(e)?);
        }
        entries.push(r);
    }
    Ok(GrainMatrix::new(rows.to_vec(), cols.to_vec(), entries)?)
}

fn stencil(j: &J, dim: usize) -> R<Vec<Vec<i128>>> {
    if let J::Str(name) = j {
        return match name.as_str() {
            "axial" => Ok(presets::axial_stencil(dim)?),
            "hexagonal" => {
                if dim != 2 {
                    return fmt_err(format!("'hexagonal' stencil requires a 2D space, got {dim}D"));
                }
                Ok(presets::hexagonal_stencil())
            }
            other => fmt_err(format!(
                "unknown stencil preset '{other}' (expected 'axial', 'hexagonal', or vector array)"
            )),
        };
    }
    let outer = arr(j, "stencil")?;
    let mut out = Vec::with_capacity(outer.len());
    for v in outer {
        let va = arr(v, "stencil vector")?;
        let mut row = Vec::with_capacity(va.len());
        for x in va {
            match x.as_i128() {
                Some(i) => row.push(i),
                None => return fmt_err("stencil entries must be integers"),
            }
        }
        out.push(row);
    }
    Ok(out)
}

fn form_spec(f: &J, axes: &[Grain]) -> R<Form> {
    let tag = match f.get("tag") {
        Some(t) => {
            let s = str_req(t, "form.tag")?;
            if s.is_empty() {
                return fmt_err("form.tag must be non-empty");
            }
            Some(s.to_string())
        }
        None => None,
    };
    if let Some(p) = f.get("preset") {
        closed(f, &["preset", "grain", "tag"], "form")?;
        let ps = str_req(p, "form.preset")?;
        let g = parse_grain_fmt(str_req(req(f, "grain", "form")?, "form.grain")?, "form.grain")?;
        let form = match ps {
            "blue" => presets::blue_tagged(g, tag),
            "red" => presets::red_tagged(g, tag),
            "green" => presets::green_tagged(g, tag),
            "hyperbolic" => presets::hyperbolic_tagged(g, tag),
            "hexagonal" => presets::hexagonal_tagged(g, tag),
            other => return fmt_err(format!("unknown form preset '{other}'")),
        }?;
        if form.axis_grains() != axes {
            return Err(GeomErr::Kernel(KernelError::new(
                ErrorCode::GrainMismatch,
                "site axes differ from preset form axis grains",
            )));
        }
        return Ok(form);
    }
    closed(f, &["grain", "M", "tag"], "form")?;
    let target = parse_grain_fmt(str_req(req(f, "grain", "form")?, "form.grain")?, "form.grain")?;
    let m = arr(req(f, "M", "form")?, "form.M")?;
    let mut entries = Vec::with_capacity(m.len());
    for row in m {
        let ra = arr(row, "form.M row")?;
        let mut r = Vec::with_capacity(ra.len());
        for e in ra {
            let (v, g) = grained(e)?;
            if !is_integer_rat(v) {
                return fmt_err("form_spec.M entries must be grained integers");
            }
            let Some(vi) = v.num_big().to_i128() else {
                return fmt_err("form_spec.M entry exceeds i128");
            };
            r.push(Z::lit_in(vi, g.unwrap_or_else(Grain::one))?);
        }
        entries.push(r);
    }
    Ok(Form::new(tag, axes.to_vec(), target, entries)?)
}

fn site_spec_inner(s: &J, allow_sites_one: bool) -> R<SiteSpec> {
    if allow_sites_one {
        closed(s, &["axes", "form", "stencil", "sites"], "space")?;
        if let Some(sc) = s.get("sites") {
            if sc.as_i128() != Some(1) {
                return fmt_err("homogeneous space 'sites' must be 1 (or an array of site specs)");
            }
        }
    } else {
        closed(s, &["axes", "form", "stencil"], "site")?;
    }
    let axes = grain_list(req(s, "axes", "site")?, "site")?;
    let form = form_spec(req(s, "form", "site")?, &axes)?;
    let st = match s.get("stencil") {
        Some(t) => Some(stencil(t, form.dim())?),
        None => None,
    };
    Ok(SiteSpec::new(form, st)?)
}

fn parse_site_key(k: &str) -> R<usize> {
    if k.is_empty() || (k.len() > 1 && k.starts_with('0')) || !k.bytes().all(|b| b.is_ascii_digit()) {
        return fmt_err(format!("space.overrides key '{k}' must be a canonical non-negative integer"));
    }
    k.parse::<usize>()
        .map_err(|_| GeomErr::Format(FormatError::new(format!("space.overrides key '{k}' out of range"))))
}

fn space_preset(s: &J) -> R<Space> {
    closed(
        s,
        &["preset", "grain", "time_grain", "space_grain", "sites", "stencil", "tag", "overrides"],
        "space",
    )?;
    let preset_name = str_req(req(s, "preset", "space")?, "space.preset")?;
    let tag = match s.get("tag") {
        Some(t) => {
            let ts = str_req(t, "space.tag")?;
            if ts.is_empty() {
                return fmt_err("space.tag must be non-empty");
            }
            Some(ts.to_string())
        }
        None => None,
    };
    let num_sites = match s.get("sites") {
        Some(n) => {
            let k = pos_idx(n, "space.sites")?;
            if k > MAX_PRESET_SITES {
                return fmt_err(format!("space.sites {k} exceeds preset limit {MAX_PRESET_SITES}"));
            }
            k
        }
        None => 1,
    };
    let form = match preset_name {
        "euclidean_2d" | "euclidean_3d" | "red_2d" | "green_2d" | "hexagonal_2d" | "hyperbolic_3d" => {
            if s.get("time_grain").is_some() || s.get("space_grain").is_some() {
                return fmt_err(format!(
                    "space preset '{preset_name}' uses 'grain' (not 'time_grain'/'space_grain')"
                ));
            }
            let g = match s.get("grain") {
                Some(gj) => parse_grain_fmt(str_req(gj, "space.grain")?, "space.grain")?,
                None => Grain::one(),
            };
            match preset_name {
                "euclidean_2d" => presets::blue_tagged(g, tag)?,
                "euclidean_3d" => presets::euclidean_tagged(3, g, tag)?,
                "red_2d" => presets::red_tagged(g, tag)?,
                "green_2d" => presets::green_tagged(g, tag)?,
                "hexagonal_2d" => presets::hexagonal_tagged(g, tag)?,
                _ => presets::hyperbolic_tagged(g, tag)?,
            }
        }
        "minkowski_1_1" | "minkowski_1_3" => {
            let spatial_dim = if preset_name == "minkowski_1_1" { 1 } else { 3 };
            let (has_g, has_tg, has_sg) = (
                s.get("grain").is_some(),
                s.get("time_grain").is_some(),
                s.get("space_grain").is_some(),
            );
            if has_g && (has_tg || has_sg) {
                return fmt_err("minkowski space preset cannot combine 'grain' with 'time_grain'/'space_grain'");
            }
            if has_tg != has_sg {
                return fmt_err("minkowski space preset requires both 'time_grain' and 'space_grain' together");
            }
            let (tg, sg) = if has_tg {
                let t = parse_grain_fmt(
                    str_req(req(s, "time_grain", "space")?, "space.time_grain")?,
                    "space.time_grain",
                )?;
                let sp = parse_grain_fmt(
                    str_req(req(s, "space_grain", "space")?, "space.space_grain")?,
                    "space.space_grain",
                )?;
                (t, sp)
            } else if let Some(gj) = s.get("grain") {
                let g = parse_grain_fmt(str_req(gj, "space.grain")?, "space.grain")?;
                (g.clone(), g)
            } else {
                (Grain::one(), Grain::one())
            };
            presets::minkowski_tagged(spatial_dim, tg, sg, tag)?
        }
        other => return fmt_err(format!("unknown space preset '{other}'")),
    };
    let st = match s.get("stencil") {
        Some(t) => Some(stencil(t, form.dim())?),
        None => None,
    };
    let mut sp = Space::uniform(num_sites, form, st)?;
    if let Some(ov) = s.get("overrides") {
        let Some(entries) = ov.as_obj() else {
            return fmt_err("space.overrides must be a JSON object mapping site index to site spec");
        };
        for (k, v) in entries {
            let site_idx = parse_site_key(k)?;
            let spec = site_spec_inner(v, false)?;
            sp = sp.with_site(SiteId(site_idx), spec)?;
        }
    }
    Ok(sp)
}

fn space(s: &J) -> R<Space> {
    if !matches!(s, J::Obj(_)) {
        return fmt_err("space must be a JSON object");
    }
    if s.get("preset").is_some() {
        return space_preset(s);
    }
    if let Some(sites) = s.get("sites").filter(|x| matches!(x, J::Arr(_))) {
        closed(s, &["sites"], "space")?;
        let sa = arr(sites, "space.sites")?;
        if sa.is_empty() {
            return fmt_err("space.sites must be non-empty");
        }
        let mut v = Vec::with_capacity(sa.len());
        for x in sa {
            v.push(site_spec_inner(x, false)?);
        }
        return Ok(Space::new(v)?);
    }
    Ok(Space::new(vec![site_spec_inner(s, true)?])?)
}

fn site_axes(sp: &Space, s: SiteId) -> R<Vec<Grain>> {
    Ok(sp.site(s)?.axis_grains().to_vec())
}

fn mshow(m: &GrainMatrix) -> String {
    let rows: Vec<String> = m
        .entries()
        .iter()
        .map(|r| format!("[{}]", r.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ")))
        .collect();
    format!("[{}]", rows.join(", "))
}

fn m_symmetry(c: &J) -> R<()> {
    closed(c, &["method", "space", "site", "kind", "generators", "expect"], "symmetry")?;
    let ex = c.get("expect");
    let (want_order, want_rf) = if let Some(e) = ex {
        closed(e, &["group_order", "regrain_factor"], "symmetry.expect")?;
        let wo = match e.get("group_order") {
            Some(o) => Some(pos_idx(o, "expect.group_order")?),
            None => None,
        };
        let wrf = match e.get("regrain_factor") {
            Some(rf) => {
                let J::Num(n) = rf else {
                    return fmt_err("expect.regrain_factor must be a positive integer");
                };
                let b = big(n)?;
                if b <= BigInt::ZERO {
                    return fmt_err("expect.regrain_factor must be >= 1");
                }
                Some(b)
            }
            None => None,
        };
        (wo, wrf)
    } else {
        (None, None)
    };
    let sp = space(req(c, "space", "symmetry")?)?;
    let site = SiteId(idx(req(c, "site", "symmetry")?, "symmetry.site")?);
    let lattice = match str_req(req(c, "kind", "symmetry")?, "symmetry.kind")? {
        "lattice" => true,
        "rational" => false,
        k => return fmt_err(format!("symmetry.kind must be 'lattice' or 'rational', got '{k}'")),
    };
    let axes = site_axes(&sp, site)?;
    let gens_arr = arr(req(c, "generators", "symmetry")?, "symmetry.generators")?;
    if gens_arr.is_empty() {
        return fmt_err("symmetry.generators must be a non-empty array");
    }
    let mut gens = Vec::with_capacity(gens_arr.len());
    for g in gens_arr {
        gens.push(gmatrix(g, &axes, &axes)?);
    }
    let cert = SymCert::verify(&sp, site, lattice, gens, want_order)?;
    if let Some(want) = want_rf {
        let got = match cert.kind() {
            SymKind::Lattice => BigInt::ONE,
            SymKind::Rational { regrain_factor } => *regrain_factor,
        };
        if got != want {
            return mism(format!("regrain_factor {got}, expected {want}"));
        }
    }
    Ok(())
}

fn m_transport(c: &J) -> R<()> {
    closed(c, &["method", "space", "edges", "expect"], "transport")?;
    let ex = c.get("expect");
    if let Some(e) = ex {
        closed(e, &["flat_loop", "holonomy"], "transport.expect")?;
        if let Some(f) = e.get("flat_loop") {
            if !matches!(f, J::Bool(_)) {
                return fmt_err("expect.flat_loop must be a boolean");
            }
        }
    }
    let sp = space(req(c, "space", "transport")?)?;
    let edges_arr = arr(req(c, "edges", "transport")?, "transport.edges")?;
    if edges_arr.is_empty() {
        return fmt_err("transport.edges must be a non-empty array");
    }
    let mut edges = Vec::with_capacity(edges_arr.len());
    for e in edges_arr {
        closed(e, &["from", "to", "map"], "transport edge")?;
        let from = SiteId(idx(req(e, "from", "edge")?, "edge.from")?);
        let to = SiteId(idx(req(e, "to", "edge")?, "edge.to")?);
        let map = gmatrix(req(e, "map", "edge")?, &site_axes(&sp, to)?, &site_axes(&sp, from)?)?;
        edges.push(TransportEdge { from, to, map });
    }
    let cert = TransportCert::verify(&sp, edges)?;
    if let Some(e) = ex {
        if let Some(J::Bool(want)) = e.get("flat_loop") {
            let got = cert.is_flat_loop()?;
            if got != *want {
                return mism(format!(
                    "flat_loop {got}, expected {want}; holonomy {}",
                    mshow(cert.total_map())
                ));
            }
        }
        if let Some(h) = e.get("holonomy") {
            let got = cert.holonomy()?;
            let want = gmatrix(h, got.row_grains(), got.col_grains())?;
            if got.entries() != want.entries() {
                return mism(format!("holonomy {}, expected {}", mshow(got), mshow(&want)));
            }
        }
    }
    Ok(())
}

fn projection(p: &J) -> R<Projection> {
    let mode = str_req(req(p, "mode", "projection")?, "projection.mode")?;
    match mode {
        "lossy" => closed(p, &["codomain", "map", "mode", "dropped"], "projection")?,
        "recoverable" => closed(p, &["codomain", "map", "mode"], "projection")?,
        _ => return fmt_err("projection.mode must be 'recoverable' or 'lossy'"),
    }
    let k = pos_idx(req(p, "codomain", "projection")?, "projection.codomain")?;
    if k > MAX_ABSTRACTION_CODOMAIN {
        return Err(GeomErr::Skip(format!(
            "projection.codomain {k} exceeds work limit {MAX_ABSTRACTION_CODOMAIN}"
        )));
    }
    let map_arr = arr(req(p, "map", "projection")?, "projection.map")?;
    if map_arr.is_empty() {
        return fmt_err("projection.map must be non-empty");
    }
    if map_arr.len() > MAX_ABSTRACTION_DOMAIN {
        return Err(GeomErr::Skip(format!(
            "projection.map length {} exceeds work limit {MAX_ABSTRACTION_DOMAIN}",
            map_arr.len()
        )));
    }
    let mut map = Vec::with_capacity(map_arr.len());
    for x in map_arr {
        map.push(idx(x, "projection.map")?);
    }
    let dropped = match p.get("dropped") {
        Some(d) => Some(str_req(d, "projection.dropped")?.to_string()),
        None => None,
    };
    let pi = Projection::new(k, map)?;
    match mode {
        "lossy" => {
            pi.classify_lossy(64, dropped.unwrap_or_default())?;
        }
        "recoverable" => {
            pi.classify_recoverable(64)?;
        }
        _ => return fmt_err("projection.mode must be 'recoverable' or 'lossy'"),
    }
    Ok(pi)
}

fn usize_table(j: &J, what: &str) -> R<Vec<Vec<usize>>> {
    let outer = arr(j, what)?;
    let mut t = Vec::with_capacity(outer.len());
    for row in outer {
        let ra = arr(row, what)?;
        let mut r = Vec::with_capacity(ra.len());
        for x in ra {
            r.push(idx(x, what)?);
        }
        t.push(r);
    }
    Ok(t)
}

fn machine(step: &J) -> R<FiniteMachine> {
    let t = usize_table(step, "step")?;
    let m = t.first().map_or(0, Vec::len);
    if t.is_empty() || m == 0 {
        return fmt_err("step must be a non-empty table");
    }
    Ok(FiniteMachine::new(t.len(), m, t)?)
}

fn bit_matrix(j: &J, what: &str) -> R<Vec<Vec<bool>>> {
    let outer = arr(j, what)?;
    let n = outer.len();
    let mut out = Vec::with_capacity(n);
    for (r_idx, row) in outer.iter().enumerate() {
        let ra = arr(row, what)?;
        if ra.len() != n {
            return fmt_err(format!("{what}: row {r_idx} has length {}, expected {n}", ra.len()));
        }
        let mut bits = Vec::with_capacity(n);
        for (c_idx, x) in ra.iter().enumerate() {
            match x.as_i128() {
                Some(0) => bits.push(false),
                Some(1) => bits.push(true),
                _ => return fmt_err(format!("{what}[{r_idx}][{c_idx}] must be integer 0 or 1")),
            }
        }
        out.push(bits);
    }
    Ok(out)
}

fn order_of(j: &J) -> R<Order> {
    let bits = bit_matrix(j, "order")?;
    let n = bits.len();
    if n == 0 {
        return fmt_err("order matrix must be non-empty (n >= 1)");
    }
    crate::library::preservation::check_order_budget(n, n).map_err(GeomErr::Skip)?;
    let mut rel = Rel::empty(n);
    for (i, row) in bits.iter().enumerate() {
        for (k, &b) in row.iter().enumerate() {
            if b {
                rel.insert(i, k)?;
            }
        }
    }
    Ok(Order::order(rel)?)
}

fn compare_quotient(got: &Order, want_j: &J) -> R<()> {
    let want = bit_matrix(want_j, "expect.quotient_order")?;
    let n = got.n();
    if want.len() != n {
        return mism(format!("quotient_order size {n}, expected {}", want.len()));
    }
    for (i, row) in want.iter().enumerate() {
        for (j, &wb) in row.iter().enumerate() {
            let gb = got.le(i, j)?;
            if gb != wb {
                return mism(format!(
                    "quotient_order[{i}][{j}] = {}, expected {}",
                    usize::from(gb),
                    usize::from(wb)
                ));
            }
        }
    }
    Ok(())
}

fn m_abstraction(c: &J) -> R<()> {
    closed(c, &["method", "projection", "target"], "abstraction")?;
    let t = req(c, "target", "abstraction")?;
    if !matches!(t, J::Obj(_)) {
        return fmt_err("abstraction.target must be a JSON object");
    }
    let kind = str_req(req(t, "kind", "abstraction.target")?, "abstraction.target.kind")?;
    let forbid_pi = || -> R<()> {
        if c.get("projection").is_some() {
            return fmt_err(format!("abstraction target '{kind}' does not accept a 'projection' field"));
        }
        Ok(())
    };
    let req_pi = || -> R<Projection> {
        let p = req(c, "projection", "abstraction")?;
        projection(p)
    };
    match kind {
        "congruence" => {
            closed(t, &["kind", "step", "expect"], "congruence")?;
            let ex = t.get("expect");
            if let Some(e) = ex {
                closed(e, &["quotient_step"], "congruence.expect")?;
            }
            let want_q = match ex.and_then(|e| e.get("quotient_step")) {
                Some(q) => Some(usize_table(q, "quotient_step")?),
                None => None,
            };
            let mc = machine(req(t, "step", "congruence")?)?;
            let pi = req_pi()?;
            let cert = CongruenceCert::verify(&mc, &pi)?;
            if let Some(want) = want_q {
                let k = cert.projection().codomain();
                let m = cert.quotient().num_inputs();
                let mut got = Vec::new();
                for a in 0..k {
                    let mut r = Vec::new();
                    for i in 0..m {
                        r.push(cert.quotient().step(a, i)?);
                    }
                    got.push(r);
                }
                if got != want {
                    return mism(format!("quotient_step {got:?}, expected {want:?}"));
                }
            }
            Ok(())
        }
        "nondet_quotient" => {
            closed(t, &["kind", "step", "observable", "active", "expect"], "nondet_quotient")?;
            let ex = t.get("expect");
            if let Some(e) = ex {
                closed(e, &["transitions", "intervals"], "nondet_quotient.expect")?;
            }
            let want_tr = match ex.and_then(|e| e.get("transitions")) {
                Some(tr) => Some(
                    arr(tr, "expect.transitions")?
                        .iter()
                        .map(|r| usize_table(r, "transitions"))
                        .collect::<R<Vec<_>>>()?,
                ),
                None => None,
            };
            let want_ivs: Option<Vec<(Rat, Rat)>> = match ex.and_then(|e| e.get("intervals")) {
                Some(ivs) => {
                    let mut out = Vec::new();
                    for want in arr(ivs, "expect.intervals")? {
                        let w = arr(want, "expect.intervals item")?;
                        if w.len() != 2 {
                            return fmt_err("each interval expectation must be a 2-element [lo, hi] array");
                        }
                        let (Some(w0), Some(w1)) = (w.first(), w.get(1)) else {
                            return fmt_err("each interval expectation is [lo, hi]");
                        };
                        out.push((rat(w0)?, rat(w1)?));
                    }
                    Some(out)
                }
                None => None,
            };
            if want_ivs.is_some() && t.get("observable").is_none() {
                return fmt_err("nondet_quotient: expect.intervals requires 'observable'");
            }
            let raw_obs = match t.get("observable") {
                Some(obs_j) => Some(arr(obs_j, "observable")?.iter().map(rat).collect::<R<Vec<_>>>()?),
                None => None,
            };
            let raw_active = match t.get("active") {
                Some(a) => Some(usize_table(a, "active")?),
                None => None,
            };
            let mc = machine(req(t, "step", "nondet_quotient")?)?;
            let p = req_pi()?;
            let k = p.codomain();
            let nq = NondetQuotient::from_projection(&mc, &p)?;
            let parsed_obs: Option<Vec<Rat>> = match raw_obs {
                Some(obs) => {
                    if obs.len() != mc.num_states() {
                        return Err(GeomErr::Kernel(KernelError::new(
                            ErrorCode::WidthMismatch,
                            format!("observable length {} != state count {}", obs.len(), mc.num_states()),
                        )));
                    }
                    Some(obs)
                }
                None => None,
            };
            let parsed_active: Option<Vec<Set>> = match raw_active {
                Some(rows) => {
                    let mut sets = Vec::with_capacity(rows.len());
                    for row in &rows {
                        sets.push(Set::from_members(k, row)?);
                    }
                    Some(sets)
                }
                None => None,
            };
            if let Some(want) = want_tr {
                let m = mc.num_inputs();
                if want.len() != k {
                    return mism("transitions shape differs from the quotient");
                }
                for (a, row) in want.iter().enumerate() {
                    if row.len() != m {
                        return mism("transitions shape differs from the quotient");
                    }
                    for (i, set) in row.iter().enumerate() {
                        let got: Vec<usize> = nq.transitions(a, i)?.iter().collect();
                        let mut w = set.clone();
                        w.sort_unstable();
                        w.dedup();
                        if got != w {
                            return mism(format!("transitions[{a}][{i}] {got:?}, expected {w:?}"));
                        }
                    }
                }
            }
            if let Some(ivs_want) = want_ivs {
                let Some(obs) = parsed_obs else {
                    return fmt_err("nondet_quotient: expect.intervals requires 'observable'");
                };
                let active_sets: Vec<Set> = match parsed_active {
                    Some(sets) => sets,
                    None => (0..k).map(|c| Set::from_members(k, &[c])).collect::<Result<_, _>>()?,
                };
                if active_sets.len() != ivs_want.len() {
                    return mism("intervals count differs from active-set count");
                }
                for (active, (wl, wh)) in active_sets.iter().zip(ivs_want) {
                    let est = nq.observable_interval(active, &obs)?;
                    let Bound::Interval { lo, hi } = est.bound() else {
                        return mism("observable_interval did not return an interval bound");
                    };
                    if *lo != wl || *hi != wh {
                        return mism(format!("interval [{lo}, {hi}], expected [{wl}, {wh}]"));
                    }
                }
            }
            Ok(())
        }
        "coarsen_order" => {
            let mode = str_req(req(t, "mode", "coarsen_order")?, "coarsen_order.mode")?;
            match mode {
                "decimate" => {
                    forbid_pi()?;
                    closed(t, &["kind", "mode", "order", "inclusion", "expect"], "coarsen_order")?;
                }
                "volume_only" | "weak_acyclic" | "strong_congruent" => {
                    closed(t, &["kind", "mode", "order", "expect"], "coarsen_order")?;
                }
                other => return fmt_err(format!("unknown coarsen_order mode '{other}'")),
            }
            let ex = t.get("expect");
            if let Some(e) = ex {
                match mode {
                    "volume_only" => closed(e, &["counts"], "coarsen_order.expect")?,
                    "decimate" | "weak_acyclic" | "strong_congruent" => {
                        closed(e, &["quotient_order"], "coarsen_order.expect")?;
                    }
                    _ => {}
                }
            }
            match mode {
                "volume_only" => {
                    let want_counts = match ex.and_then(|e| e.get("counts")) {
                        Some(wc) => Some(
                            arr(wc, "expect.counts")?
                                .iter()
                                .map(|x| idx(x, "counts").map(|u| u as u128))
                                .collect::<R<Vec<_>>>()?,
                        ),
                        None => None,
                    };
                    let pi = req_pi()?;
                    let ord = order_of(req(t, "order", "coarsen_order")?)?;
                    let ms = order_volume_count(&ord, &pi, 64)?;
                    if let Some(want) = want_counts {
                        let got: Vec<u128> = ms.counts().to_vec();
                        if got != want {
                            return mism(format!("counts {got:?}, expected {want:?}"));
                        }
                    }
                    Ok(())
                }
                "decimate" => {
                    let inc: Vec<usize> = arr(req(t, "inclusion", "decimate")?, "inclusion")?
                        .iter()
                        .map(|x| idx(x, "inclusion"))
                        .collect::<R<_>>()?;
                    let want_q = match ex.and_then(|e| e.get("quotient_order")) {
                        Some(wq) => Some(bit_matrix(wq, "expect.quotient_order")?),
                        None => None,
                    };
                    let ord = order_of(req(t, "order", "coarsen_order")?)?;
                    let sub = decimate(&ord, &inc)?;
                    if let Some(wq) = ex.and_then(|e| e.get("quotient_order")) {
                        let _ = want_q;
                        compare_quotient(&sub, wq)?;
                    }
                    Ok(())
                }
                "weak_acyclic" | "strong_congruent" => {
                    let want_q = match ex.and_then(|e| e.get("quotient_order")) {
                        Some(wq) => Some(bit_matrix(wq, "expect.quotient_order")?),
                        None => None,
                    };
                    let pi = req_pi()?;
                    let ord = order_of(req(t, "order", "coarsen_order")?)?;
                    let m = if mode == "weak_acyclic" {
                        CoarsenMode::WeakAcyclic
                    } else {
                        CoarsenMode::StrongCongruent
                    };
                    let cert = CoarsenCert::verify(&ord, &pi, m)?;
                    if let Some(wq) = ex.and_then(|e| e.get("quotient_order")) {
                        let _ = want_q;
                        compare_quotient(cert.coarse_order(), wq)?;
                    }
                    Ok(())
                }
                other => fmt_err(format!("unknown coarsen_order mode '{other}'")),
            }
        }
        "alexandrov_profile" => {
            forbid_pi()?;
            closed(t, &["kind", "order", "event", "expect"], "alexandrov_profile")?;
            let ex = t.get("expect");
            if let Some(e) = ex {
                closed(e, &["past_profile", "future_profile"], "alexandrov_profile.expect")?;
            }
            let want_past = match ex.and_then(|e| e.get("past_profile")) {
                Some(wp) => Some(arr(wp, "past_profile")?.iter().map(|x| idx(x, "past_profile")).collect::<R<Vec<_>>>()?),
                None => None,
            };
            let want_future = match ex.and_then(|e| e.get("future_profile")) {
                Some(wf) => Some(arr(wf, "future_profile")?.iter().map(|x| idx(x, "future_profile")).collect::<R<Vec<_>>>()?),
                None => None,
            };
            let ev = idx(req(t, "event", "alexandrov_profile")?, "event")?;
            let ord = order_of(req(t, "order", "alexandrov_profile")?)?;
            let (past, future) = alexandrov_profile(&ord, ev)?;
            if let Some(want) = want_past {
                if past != want {
                    return mism(format!("past_profile {past:?}, expected {want:?}"));
                }
            }
            if let Some(want) = want_future {
                if future != want {
                    return mism(format!("future_profile {future:?}, expected {want:?}"));
                }
            }
            Ok(())
        }
        "vertex_transitive" => {
            forbid_pi()?;
            closed(t, &["kind", "adjacency", "generators"], "vertex_transitive")?;
            let adj = usize_table(req(t, "adjacency", "vertex_transitive")?, "adjacency")?;
            let gens = usize_table(req(t, "generators", "vertex_transitive")?, "generators")?;
            verify_vertex_transitive(&adj, &gens)?;
            Ok(())
        }
        other => fmt_err(format!("unknown abstraction target kind '{other}'")),
    }
}

/// Evaluate one `symmetry`, `transport`, or `abstraction` `check` object.
pub fn check(c: &J) -> R<()> {
    match str_req(req(c, "method", "check")?, "check.method")? {
        "symmetry" => m_symmetry(c),
        "transport" => m_transport(c),
        "abstraction" => m_abstraction(c),
        other => fmt_err(format!("unsupported geometry/abstraction method '{other}'")),
    }
}
