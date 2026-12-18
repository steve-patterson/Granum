//! v0.3 checker: symmetry, transport, and finite abstraction claims.
//!
//! Methods: `symmetry`, `transport`, `abstraction` (see
//! `schemas/granum_v0.3.schema.json`). Every verdict comes from the sealed
//! kernel/library certificates; expectations that disagree with the exact result
//! are mismatches, never silent passes.

use crate::kernel::bigint::BigInt;
use crate::kernel::error::KResult;
use crate::kernel::finset::Set;
use crate::kernel::grain::{Grain, SiteId};
use crate::kernel::measure::Form;
use crate::kernel::order::Order;
use crate::kernel::projection::Projection;
use crate::kernel::relation::Rel;
use crate::kernel::scalar::Z;
use crate::library::abstraction::{
    alexandrov_profile, decimate, order_volume_count, CoarsenCert, CoarsenMode, CongruenceCert, FiniteMachine,
    NondetQuotient,
};
use crate::library::rat::Rat;
use crate::library::symmetry::{presets, GrainMatrix, SiteSpec, Space, SymCert, SymKind, TransportCert, TransportEdge};
use crate::{Bound, ErrorCode, FormatError, KernelError};

use super::algebra::Fail;
use super::common::J;

type R<T> = Result<T, Fail>;

fn fmt_err<T>(m: impl Into<String>) -> R<T> {
    Err(Fail::Format(FormatError::new(m)))
}

fn mism<T>(m: impl Into<String>) -> R<T> {
    Err(Fail::Mismatch(m.into()))
}

/// True iff `c` is a v0.3 claim (directly or wrapped in `reject`).
pub fn is_v03(c: &J) -> bool {
    let m = c.get("method").map(J::str).unwrap_or("");
    if matches!(m, "symmetry" | "transport" | "abstraction") {
        return true;
    }
    m == "reject" && c.get("inner").is_some_and(is_v03)
}

fn closed(o: &J, allowed: &[&str], what: &str) -> R<()> {
    let J::Obj(kv) = o else {
        return fmt_err(format!("{what} must be a JSON object"));
    };
    for (k, _) in kv {
        if !allowed.contains(&k.as_str()) {
            return fmt_err(format!("{what}: unknown field '{k}'"));
        }
    }
    Ok(())
}

fn arr<'a>(j: &'a J, what: &str) -> R<&'a [J]> {
    match j {
        J::Arr(a) => Ok(a),
        _ => fmt_err(format!("{what}: expected a JSON array")),
    }
}

fn str_req<'a>(j: &'a J, what: &str) -> R<&'a str> {
    match j {
        J::Str(s) => Ok(s),
        _ => fmt_err(format!("{what}: expected a JSON string")),
    }
}

fn parse_grain_fmt(s: &str, what: &str) -> R<Grain> {
    Grain::parse(s).map_err(|e| Fail::Format(FormatError::new(format!("{what}: invalid grain '{s}': {}", e.detail))))
}

fn req<'a>(o: &'a J, k: &str, what: &str) -> R<&'a J> {
    let J::Obj(_) = o else {
        return fmt_err(format!("{what} must be a JSON object"));
    };
    o.get(k).ok_or_else(|| Fail::Format(FormatError::new(format!("{what}: missing required '{k}'"))))
}

fn idx(j: &J, what: &str) -> R<usize> {
    match j.int() {
        Some(v) if v >= 0 => usize::try_from(v).map_err(|_| Fail::Format(FormatError::new(format!("{what}: integer too large")))),
        _ => fmt_err(format!("{what}: expected a non-negative integer")),
    }
}

fn pos_idx(j: &J, what: &str) -> R<usize> {
    let v = idx(j, what)?;
    if v == 0 {
        return fmt_err(format!("{what}: expected a positive integer >= 1"));
    }
    Ok(v)
}

// ----------------------------------------------------------------------------- exact rationals

fn big(s: &str) -> R<BigInt> {
    BigInt::from_decimal(s).map_err(|_| Fail::Format(FormatError::new(format!("invalid integer '{s}'"))))
}

fn rat(j: &J) -> R<Rat> {
    let s = match j {
        J::Num(n) => n.clone(),
        J::Str(s) => s.clone(),
        _ => return fmt_err("expected a rational (integer or 'p/q' string)"),
    };
    let (n, d) = match s.split_once('/') {
        Some((a, b)) => (a.to_string(), b.to_string()),
        None => (s.clone(), "1".to_string()),
    };
    let digits_ok = |t: &str, sign: bool| {
        let t = if sign { t.strip_prefix('-').unwrap_or(t) } else { t };
        !t.is_empty() && t.bytes().all(|b| b.is_ascii_digit())
    };
    if !digits_ok(&n, true) || !digits_ok(&d, false) {
        return fmt_err(format!("invalid rational '{s}'"));
    }
    let db = big(&d)?;
    if db.is_zero() {
        return fmt_err(format!("invalid rational '{s}': zero denominator"));
    }
    Ok(Rat::ratio_big(big(&n)?, db)?)
}

fn is_integer_rat(r: Rat) -> bool {
    r.den_big().is_one()
}

/// Value and declared grain; grain `None` for a bare zero.
fn grained(j: &J) -> R<(Rat, Option<Grain>)> {
    match j {
        J::Num(n) if n == "0" => Ok((Rat::ZERO, None)),
        J::Str(s) if s == "0" => Ok((Rat::ZERO, None)),
        J::Str(s) => {
            let Some((v, g)) = s.split_once('@') else {
                return fmt_err(format!("nonzero grained entry '{s}' must carry '@grain'"));
            };
            Ok((rat(&J::Str(v.to_string()))?, Some(parse_grain_fmt(g, "grained entry")?)))
        }
        J::Obj(_) => {
            closed(j, &["val", "grain"], "grained entry")?;
            let v = rat(req(j, "val", "grained entry")?)?;
            let gs = str_req(req(j, "grain", "grained entry")?, "grained entry.grain")?;
            let g = parse_grain_fmt(gs, "grained entry.grain")?;
            Ok((v, Some(g)))
        }
        _ => fmt_err("invalid grained entry"),
    }
}

fn grain_list(j: &J, what: &str) -> R<Vec<Grain>> {
    let a = arr(j, &format!("{what}.axes"))?;
    if a.is_empty() {
        return fmt_err(format!("{what}: axes must be a non-empty array"));
    }
    a.iter().map(|g| parse_grain_fmt(str_req(g, &format!("{what}.axes"))?, &format!("{what}.axes"))).collect()
}

fn gmatrix(j: &J, rows: &[Grain], cols: &[Grain]) -> R<GrainMatrix> {
    let outer = arr(j, "matrix")?;
    if outer.is_empty() {
        return fmt_err("matrix must be a non-empty array of rows");
    }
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

const MAX_PRESET_SITES: usize = 256;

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
            other => fmt_err(format!("unknown stencil preset '{other}' (expected 'axial', 'hexagonal', or vector array)")),
        };
    }
    let outer = arr(j, "stencil")?;
    let mut out = Vec::with_capacity(outer.len());
    for v in outer {
        let va = arr(v, "stencil vector")?;
        let mut row = Vec::with_capacity(va.len());
        for x in va {
            match x.int() {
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
            return Err(Fail::Kernel(KernelError::new(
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
            if sc.int() != Some(1) {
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
        .map_err(|_| Fail::Format(FormatError::new(format!("space.overrides key '{k}' out of range"))))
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
        let J::Obj(entries) = ov else {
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
        .map(|r| format!("[{}]", r.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")))
        .collect();
    format!("[{}]", rows.join(", "))
}

// ----------------------------------------------------------------------------- symmetry / transport

fn m_symmetry(c: &J) -> R<bool> {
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
    Ok(true)
}

fn m_transport(c: &J) -> R<bool> {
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
                return mism(format!("flat_loop {got}, expected {want}; holonomy {}", mshow(cert.total_map())));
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
    Ok(true)
}

// ----------------------------------------------------------------------------- abstraction

fn projection(p: &J) -> R<Projection> {
    closed(p, &["codomain", "map", "mode", "dropped"], "projection")?;
    let k = pos_idx(req(p, "codomain", "projection")?, "projection.codomain")?;
    let map_arr = arr(req(p, "map", "projection")?, "projection.map")?;
    let mut map = Vec::with_capacity(map_arr.len());
    for x in map_arr {
        map.push(idx(x, "projection.map")?);
    }
    let mode = str_req(req(p, "mode", "projection")?, "projection.mode")?;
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
    let mut m = Vec::with_capacity(outer.len());
    for row in outer {
        let ra = arr(row, what)?;
        let mut r = Vec::with_capacity(ra.len());
        for x in ra {
            match x {
                J::Num(_) if x.int() == Some(0) => r.push(false),
                J::Num(_) if x.int() == Some(1) => r.push(true),
                _ => return fmt_err(format!("{what}: matrix entries must be 0 or 1")),
            }
        }
        m.push(r);
    }
    Ok(m)
}

fn order_of(j: &J) -> R<Order> {
    let m = bit_matrix(j, "order")?;
    Ok(Order::order(Rel::from_matrix(&m)?)?)
}

fn order_matrix(o: &Order) -> KResult<Vec<Vec<bool>>> {
    let mut m = Vec::new();
    for x in 0..o.n() {
        let mut r = Vec::new();
        for y in 0..o.n() {
            r.push(o.le(x, y)?);
        }
        m.push(r);
    }
    Ok(m)
}

fn compare_quotient(ex: Option<&J>, q: &Order) -> R<bool> {
    if let Some(w) = ex.and_then(|e| e.get("quotient_order")) {
        let want = bit_matrix(w, "expect.quotient_order")?;
        if order_matrix(q)? != want {
            return mism("quotient_order differs from the certified coarse order");
        }
    }
    Ok(true)
}

fn m_abstraction(c: &J) -> R<bool> {
    closed(c, &["method", "projection", "target"], "abstraction")?;
    let t = req(c, "target", "abstraction")?;
    let kind = str_req(req(t, "kind", "target")?, "target.kind")?;
    let pi = match c.get("projection") {
        Some(p) => Some(projection(p)?),
        None => None,
    };
    let need_pi = || pi.clone().ok_or_else(|| Fail::Format(FormatError::new("abstraction: missing required 'projection'")));
    match kind {
        "congruence" => {
            closed(t, &["kind", "step", "expect"], "congruence")?;
            let ex = t.get("expect");
            if let Some(e) = ex {
                closed(e, &["quotient_step"], "congruence.expect")?;
            }
            let mc = machine(req(t, "step", "congruence")?)?;
            let cert = CongruenceCert::verify(&mc, &need_pi()?)?;
            if let Some(q) = ex.and_then(|e| e.get("quotient_step")) {
                let want = usize_table(q, "quotient_step")?;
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
            Ok(true)
        }
        "nondet_quotient" => {
            closed(t, &["kind", "step", "observable", "active", "expect"], "nondet_quotient")?;
            let ex = t.get("expect");
            if let Some(e) = ex {
                closed(e, &["transitions", "intervals"], "nondet_quotient.expect")?;
            }
            let mc = machine(req(t, "step", "nondet_quotient")?)?;
            let p = need_pi()?;
            let k = p.codomain();
            let nq = NondetQuotient::from_projection(&mc, &p)?;
            // Always validate supplied `observable` and `active` even when `expect.intervals` is absent (RV-35).
            let parsed_obs: Option<Vec<Rat>> = match t.get("observable") {
                Some(obs_j) => {
                    let obs: Vec<Rat> = arr(obs_j, "observable")?.iter().map(rat).collect::<R<_>>()?;
                    if obs.len() != mc.num_states() {
                        return Err(Fail::Kernel(KernelError::new(
                            ErrorCode::WidthMismatch,
                            format!("observable length {} != state count {}", obs.len(), mc.num_states()),
                        )));
                    }
                    Some(obs)
                }
                None => None,
            };
            let parsed_active: Option<Vec<Set>> = match t.get("active") {
                Some(a) => {
                    let rows = usize_table(a, "active")?;
                    let mut sets = Vec::with_capacity(rows.len());
                    for row in &rows {
                        sets.push(Set::from_members(k, row)?);
                    }
                    Some(sets)
                }
                None => None,
            };
            if let Some(tr) = ex.and_then(|e| e.get("transitions")) {
                let want: Vec<Vec<Vec<usize>>> =
                    arr(tr, "expect.transitions")?.iter().map(|r| usize_table(r, "transitions")).collect::<R<_>>()?;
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
            if let Some(ivs) = ex.and_then(|e| e.get("intervals")) {
                let Some(obs) = parsed_obs else {
                    return fmt_err("nondet_quotient: expect.intervals requires 'observable'");
                };
                let active_sets: Vec<Set> = match parsed_active {
                    Some(sets) => sets,
                    None => (0..k).map(|c| Set::from_members(k, &[c])).collect::<Result<_, _>>()?,
                };
                let ivs_arr = arr(ivs, "expect.intervals")?;
                if active_sets.len() != ivs_arr.len() {
                    return mism("intervals count differs from active-set count");
                }
                for (active, want) in active_sets.iter().zip(ivs_arr) {
                    let est = nq.observable_interval(active, &obs)?;
                    let Bound::Interval { lo, hi } = est.bound() else {
                        return mism("observable_interval did not return an interval bound");
                    };
                    let w = arr(want, "expect.intervals item")?;
                    if w.len() != 2 {
                        return fmt_err("each interval expectation must be a 2-element [lo, hi] array");
                    }
                    let (Some(w0), Some(w1)) = (w.first(), w.get(1)) else {
                        return fmt_err("each interval expectation is [lo, hi]");
                    };
                    let (wl, wh) = (rat(w0)?, rat(w1)?);
                    if *lo != wl || *hi != wh {
                        return mism(format!("interval [{lo}, {hi}], expected [{wl}, {wh}]"));
                    }
                }
            }
            Ok(true)
        }
        "coarsen_order" => {
            closed(t, &["kind", "mode", "order", "inclusion", "expect"], "coarsen_order")?;
            let mode = str_req(req(t, "mode", "coarsen_order")?, "coarsen_order.mode")?;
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
            let ord = order_of(req(t, "order", "coarsen_order")?)?;
            match mode {
                "volume_only" => {
                    let v = order_volume_count(&ord, &need_pi()?, 64)?;
                    if let Some(cs) = ex.and_then(|e| e.get("counts")) {
                        let want: Vec<u128> =
                            arr(cs, "expect.counts")?.iter().map(|x| idx(x, "counts").map(|u| u as u128)).collect::<R<_>>()?;
                        if v.counts() != want.as_slice() {
                            return mism(format!("counts {:?}, expected {want:?}", v.counts()));
                        }
                    }
                    Ok(true)
                }
                "decimate" => {
                    let inc: Vec<usize> = arr(req(t, "inclusion", "decimate")?, "inclusion")?
                        .iter()
                        .map(|x| idx(x, "inclusion"))
                        .collect::<R<_>>()?;
                    let d = decimate(&ord, &inc)?;
                    compare_quotient(ex, &d)
                }
                "weak_acyclic" | "strong_congruent" => {
                    let m = if mode == "weak_acyclic" { CoarsenMode::WeakAcyclic } else { CoarsenMode::StrongCongruent };
                    let cert = CoarsenCert::verify(&ord, &need_pi()?, m)?;
                    compare_quotient(ex, cert.coarse_order())
                }
                other => fmt_err(format!("unknown coarsen_order mode '{other}'")),
            }
        }
        "alexandrov_profile" => {
            closed(t, &["kind", "order", "event", "expect"], "alexandrov_profile")?;
            let ex = t.get("expect");
            if let Some(e) = ex {
                closed(e, &["past_profile", "future_profile"], "alexandrov_profile.expect")?;
            }
            let ord = order_of(req(t, "order", "alexandrov_profile")?)?;
            let ev = idx(req(t, "event", "alexandrov_profile")?, "event")?;
            let (past, future) = alexandrov_profile(&ord, ev)?;
            if let Some(e) = ex {
                for (key, got) in [("past_profile", &past), ("future_profile", &future)] {
                    if let Some(w) = e.get(key) {
                        let want: Vec<usize> = arr(w, key)?.iter().map(|x| idx(x, key)).collect::<R<_>>()?;
                        if *got != want {
                            return mism(format!("{key} {got:?}, expected {want:?}"));
                        }
                    }
                }
            }
            Ok(true)
        }
        "vertex_transitive" => {
            closed(t, &["kind", "adjacency", "generators"], "vertex_transitive")?;
            let adj = usize_table(req(t, "adjacency", "vertex_transitive")?, "adjacency")?;
            let gens = usize_table(req(t, "generators", "vertex_transitive")?, "generators")?;
            crate::library::abstraction::verify_vertex_transitive(&adj, &gens)?;
            Ok(true)
        }
        other => fmt_err(format!("unknown abstraction target kind '{other}'")),
    }
}

/// Check a v0.3 claim (or a `reject` wrapping one).
pub fn check(c: &J) -> R<bool> {
    if !matches!(c, J::Obj(_)) {
        return fmt_err("claim must be a JSON object");
    }
    super::common::no_floats(c, "v0.3").map_err(|m| Fail::Format(FormatError::new(m)))?;
    match str_req(req(c, "method", "claim")?, "claim.method")? {
        "symmetry" => m_symmetry(c),
        "transport" => m_transport(c),
        "abstraction" => m_abstraction(c),
        "reject" => {
            closed(c, &["method", "expect_error", "expect_detail", "expect_counterexample", "inner"], "reject")?;
            let want = str_req(req(c, "expect_error", "reject")?, "reject.expect_error")?;
            let detail = match c.get("expect_detail") {
                Some(d) => {
                    let s = str_req(d, "reject.expect_detail")?;
                    if s.is_empty() {
                        return fmt_err("reject.expect_detail must be non-empty");
                    }
                    Some(s)
                }
                None => None,
            };
            if want == "CertificateInvalid" && detail.is_none() {
                return fmt_err("'expect_detail' is required for CertificateInvalid");
            }
            let want_ce: Option<Vec<i128>> = match c.get("expect_counterexample") {
                Some(ce) => {
                    let mut pts = Vec::new();
                    for x in arr(ce, "reject.expect_counterexample")? {
                        match x.int() {
                            Some(v) => pts.push(v),
                            None => return fmt_err("reject.expect_counterexample entries must be integers"),
                        }
                    }
                    Some(pts)
                }
                None => None,
            };
            let inner = req(c, "inner", "reject")?;
            match check(inner) {
                Err(Fail::Kernel(e)) => {
                    if e.code.name() != want {
                        return mism(format!("raised {}, expected {want}: {e}", e.code));
                    }
                    if let Some(d) = detail {
                        super::common::detail_matches(d, &e).map_err(Fail::Mismatch)?;
                    }
                    if let Some(pts) = want_ce {
                        if e.counterexample.as_deref() != Some(pts.as_slice()) {
                            return mism(format!(
                                "counterexample {:?}, expected {:?}",
                                e.counterexample, pts
                            ));
                        }
                    }
                    Ok(true)
                }
                Err(Fail::Mismatch(m)) => mism(format!("inner check mismatched instead of raising {want}: {m}")),
                Err(f @ Fail::Format(_)) => Err(f),
                Err(u @ Fail::Unsupported(_)) => Err(u),
                Ok(_) => mism(format!("inner check succeeded but {want} was required")),
            }
        }
        m => Err(Fail::Unsupported(format!("method {m}"))),
    }
}
