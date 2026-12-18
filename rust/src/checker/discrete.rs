//! Thin, strict JSON adapters for `estimate`, `order`, and `chromo` claims (`spec: "0.5"`).
//!
//! Each adapter validates a closed JSON object, enforces finite work budgets
//! before exponential enumeration, delegates directly to `library::{estcmp,
//! estreg, orders, chromo}`, and emits a structured JSON `report`.

use crate::kernel::bigint::BigInt;
use crate::kernel::error::KernelError;
use crate::kernel::estimate::{Bound, Est, EstCmp, Tri};
use crate::kernel::order::{Order, StrictOrder};
use crate::kernel::relation::Rel;
use crate::library::chromo::{self, Colour};
use crate::library::estcmp::{self, Span};
use crate::library::estreg;
use crate::library::orders;
use crate::library::rat::Rat;
use crate::FormatError;

use super::json::{json_string, J};

/// Outcome of a `discrete` (`estimate` / `order` / `chromo`) check.
#[derive(Debug)]
pub struct DiscreteOk {
    /// Verdict (`"pass"`, `"reject"`, or `"undetermined"`).
    pub verdict: &'static str,
    /// Human-readable reason.
    pub reason: String,
    /// Compact serialized JSON report object.
    pub report_json: String,
}

/// Errors returned by [`check`].
#[derive(Debug)]
pub enum DiscreteErr {
    /// Malformed JSON shape or field (`format_error`, exit 2).
    Format(FormatError),
    /// Typed kernel rejection (`reject`, exit 0).
    Kernel(KernelError),
    /// Work-budget cap exceeded (`skip`, exit 3).
    Skip(String),
}

impl From<KernelError> for DiscreteErr {
    fn from(e: KernelError) -> Self {
        DiscreteErr::Kernel(e)
    }
}

type R<T> = Result<T, DiscreteErr>;

const MAX_ORDER_N: usize = 64;
const MAX_SUBSET_N: usize = 20;
const MAX_PERM_N: usize = 9;

fn fmt_err<T>(m: impl Into<String>) -> R<T> {
    Err(DiscreteErr::Format(FormatError::new(m)))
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
        .ok_or_else(|| DiscreteErr::Format(FormatError::new(format!("missing required field '{k}' in {ctx}"))))
}

fn str_req<'a>(j: &'a J, what: &str) -> R<&'a str> {
    j.as_str()
        .ok_or_else(|| DiscreteErr::Format(FormatError::new(format!("{what} must be a string"))))
}

fn arr<'a>(j: &'a J, what: &str) -> R<&'a [J]> {
    j.as_arr()
        .ok_or_else(|| DiscreteErr::Format(FormatError::new(format!("{what} must be an array"))))
}

fn big(s: &str) -> R<BigInt> {
    BigInt::from_decimal(s).map_err(|_| DiscreteErr::Format(FormatError::new(format!("invalid integer '{s}'"))))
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

fn rat(j: &J, what: &str) -> R<Rat> {
    match j {
        J::Num(s) if !s.contains(['.', 'e', 'E']) => rat_str(s),
        J::Str(s) => rat_str(s),
        _ => fmt_err(format!("{what} must be an integer or 'p/q' rational")),
    }
}

fn u64_pos(j: &J, what: &str) -> R<u64> {
    let v = j
        .as_u64()
        .ok_or_else(|| DiscreteErr::Format(FormatError::new(format!("{what} must be a non-negative integer"))))?;
    if v == 0 {
        return fmt_err(format!("{what} must be >= 1"));
    }
    Ok(v)
}

fn u128_nonneg(j: &J, what: &str) -> R<u128> {
    match j {
        J::Num(s) if !s.starts_with('-') && !s.contains(['.', 'e', 'E']) => s
            .parse::<u128>()
            .map_err(|_| DiscreteErr::Format(FormatError::new(format!("{what} out of u128 range")))),
        _ => fmt_err(format!("{what} must be a non-negative integer")),
    }
}

fn i128_int(j: &J, what: &str) -> R<i128> {
    j.as_i128()
        .ok_or_else(|| DiscreteErr::Format(FormatError::new(format!("{what} must be an integer"))))
}

fn rat_vec(j: &J, what: &str) -> R<Vec<Rat>> {
    let items = arr(j, what)?;
    if items.is_empty() {
        return fmt_err(format!("{what} must be non-empty"));
    }
    items.iter().enumerate().map(|(i, x)| rat(x, &format!("{what}[{i}]"))).collect()
}

/// Dispatch `estimate`, `order`, or `chromo`.
pub fn check(c: &J) -> R<DiscreteOk> {
    let method = str_req(req(c, "method", "check")?, "check.method")?;
    match method {
        "estimate" => check_estimate(c),
        "order" => check_order(c),
        "chromo" => check_chromo(c),
        other => fmt_err(format!("unexpected discrete method '{other}'")),
    }
}

fn parse_span(j: &J, ctx: &str) -> R<Span> {
    let Some(kv) = j.as_obj() else {
        return fmt_err(format!("{ctx} must be a JSON object"));
    };
    if j.get("exact").is_some() {
        closed(j, &["exact"], ctx)?;
        return Ok(Span::exact(rat(req(j, "exact", ctx)?, &format!("{ctx}.exact"))?));
    }
    if j.get("interval").is_some() {
        closed(j, &["value", "n", "interval", "label"], ctx)?;
        let val = rat(req(j, "value", ctx)?, &format!("{ctx}.value"))?;
        let n = u64_pos(req(j, "n", ctx)?, &format!("{ctx}.n"))?;
        let [lo_j, hi_j] = arr(req(j, "interval", ctx)?, &format!("{ctx}.interval"))? else {
            return fmt_err(format!("{ctx}.interval must have length 2"));
        };
        let lo = rat(lo_j, &format!("{ctx}.interval[0]"))?;
        let hi = rat(hi_j, &format!("{ctx}.interval[1]"))?;
        if let Some(l) = j.get("label") {
            let _ = str_req(l, &format!("{ctx}.label"))?;
        }
        let est = Est::new(val, n, Bound::Interval { lo, hi }, "interval")?;
        return Ok(Span::of_est(&est)?);
    }
    if j.get("estimator").is_some() {
        closed(j, &["value", "n", "estimator", "params", "label"], ctx)?;
        let val = rat(req(j, "value", ctx)?, &format!("{ctx}.value"))?;
        let n = u64_pos(req(j, "n", ctx)?, &format!("{ctx}.n"))?;
        let name = str_req(req(j, "estimator", ctx)?, &format!("{ctx}.estimator"))?;
        let entry = estreg::lookup(name)
            .ok_or_else(|| DiscreteErr::Format(FormatError::new(format!("unknown estimator '{name}' in {ctx}"))))?;
        let params = rat_vec(req(j, "params", ctx)?, &format!("{ctx}.params"))?;
        if let Some(l) = j.get("label") {
            let _ = str_req(l, &format!("{ctx}.label"))?;
        }
        let bound = entry.bound_for_n(&params, n)?;
        let est = Est::new(val, n, bound, entry.name())?;
        return Ok(Span::of_est(&est)?);
    }
    let keys: Vec<&str> = kv.iter().map(|(k, _)| k.as_str()).collect();
    fmt_err(format!("{ctx} must specify 'exact', 'interval', or 'estimator' (got keys {keys:?})"))
}

fn tri_name(t: Tri) -> &'static str {
    match t {
        Tri::True => "true",
        Tri::False => "false",
        Tri::Undetermined => "undetermined",
    }
}

fn check_estimate(c: &J) -> R<DiscreteOk> {
    closed(c, &["method", "op", "lhs", "rhs", "expect"], "estimate")?;
    let op_str = str_req(req(c, "op", "estimate")?, "estimate.op")?;
    let op = match op_str {
        "le" => EstCmp::Le,
        "lt" => EstCmp::Lt,
        "eq" => EstCmp::Eq,
        other => return fmt_err(format!("estimate.op must be 'le', 'lt', or 'eq' (got '{other}')")),
    };
    let lhs = parse_span(req(c, "lhs", "estimate")?, "estimate.lhs")?;
    let rhs = parse_span(req(c, "rhs", "estimate")?, "estimate.rhs")?;
    let outcome = estcmp::cmp(op, &lhs, &rhs)?;
    let out_str = tri_name(outcome);

    let report_json = format!(
        "{{\"method\":\"estimate\",\"op\":{},\"outcome\":{},\"lhs\":{{\"centre\":{},\"half_width_sq\":{}}},\"rhs\":{{\"centre\":{},\"half_width_sq\":{}}}}}",
        json_string(op_str),
        json_string(out_str),
        json_string(&lhs.c().to_string()),
        json_string(&lhs.h2().to_string()),
        json_string(&rhs.c().to_string()),
        json_string(&rhs.h2().to_string()),
    );

    if let Some(exp_j) = c.get("expect") {
        let exp = str_req(exp_j, "estimate.expect")?;
        if !matches!(exp, "true" | "false" | "undetermined") {
            return fmt_err(format!("estimate.expect must be 'true', 'false', or 'undetermined' (got '{exp}')"));
        }
        if exp == out_str {
            Ok(DiscreteOk {
                verdict: "pass",
                reason: format!("estimate comparison matched expected outcome '{exp}'"),
                report_json,
            })
        } else {
            Ok(DiscreteOk {
                verdict: "reject",
                reason: format!("estimate comparison gave '{out_str}', expected '{exp}'"),
                report_json,
            })
        }
    } else {
        let (verdict, reason) = match outcome {
            Tri::True => ("pass", "estimate comparison certified true"),
            Tri::False => ("reject", "estimate comparison certified false"),
            Tri::Undetermined => ("undetermined", "estimate spans overlap; comparison is undetermined"),
        };
        Ok(DiscreteOk { verdict, reason: reason.to_string(), report_json })
    }
}

fn parse_bit_matrix(j: &J, ctx: &str) -> R<Rel> {
    let rows = arr(j, ctx)?;
    let n = rows.len();
    if n == 0 {
        return fmt_err(format!("{ctx} must be non-empty (n >= 1)"));
    }
    if n > MAX_ORDER_N {
        return Err(DiscreteErr::Skip(format!("order size {n} exceeds work budget {MAX_ORDER_N}")));
    }
    let mut r = Rel::empty(n);
    for (i, row_j) in rows.iter().enumerate() {
        let row = arr(row_j, &format!("{ctx}[{i}]"))?;
        if row.len() != n {
            return fmt_err(format!("{ctx}[{i}] has length {}, expected {n}", row.len()));
        }
        for (col, cell) in row.iter().enumerate() {
            match cell.as_i128() {
                Some(0) => {}
                Some(1) => r.insert(i, col)?,
                _ => return fmt_err(format!("{ctx}[{i}][{col}] must be 0 or 1")),
            }
        }
    }
    Ok(r)
}

struct OrderExpect {
    height: Option<u128>,
    width: Option<u128>,
    links: Option<u128>,
    bd_action: Option<i128>,
    linear_extensions: Option<u128>,
    max_antichains: Option<u128>,
    automorphisms: Option<u128>,
    ordering_fraction: Option<Rat>,
}

fn parse_order_expect(ej: &J) -> R<OrderExpect> {
    closed(
        ej,
        &[
            "height",
            "width",
            "links",
            "bd_action",
            "linear_extensions",
            "max_antichains",
            "automorphisms",
            "ordering_fraction",
        ],
        "order.expect",
    )?;
    Ok(OrderExpect {
        height: match ej.get("height") {
            Some(v) => Some(u128_nonneg(v, "order.expect.height")?),
            None => None,
        },
        width: match ej.get("width") {
            Some(v) => Some(u128_nonneg(v, "order.expect.width")?),
            None => None,
        },
        links: match ej.get("links") {
            Some(v) => Some(u128_nonneg(v, "order.expect.links")?),
            None => None,
        },
        bd_action: match ej.get("bd_action") {
            Some(v) => Some(i128_int(v, "order.expect.bd_action")?),
            None => None,
        },
        linear_extensions: match ej.get("linear_extensions") {
            Some(v) => Some(u128_nonneg(v, "order.expect.linear_extensions")?),
            None => None,
        },
        max_antichains: match ej.get("max_antichains") {
            Some(v) => Some(u128_nonneg(v, "order.expect.max_antichains")?),
            None => None,
        },
        automorphisms: match ej.get("automorphisms") {
            Some(v) => Some(u128_nonneg(v, "order.expect.automorphisms")?),
            None => None,
        },
        ordering_fraction: match ej.get("ordering_fraction") {
            Some(v) => Some(rat(v, "order.expect.ordering_fraction")?),
            None => None,
        },
    })
}

fn check_order(c: &J) -> R<DiscreteOk> {
    closed(c, &["method", "kind", "matrix", "expect"], "order")?;
    let kind = match c.get("kind") {
        Some(k) => str_req(k, "order.kind")?,
        None => "reflexive",
    };
    if !matches!(kind, "reflexive" | "strict") {
        return fmt_err(format!("order.kind must be 'reflexive' or 'strict' (got '{kind}')"));
    }
    // Decode the complete expect object BEFORE checking budgets or sealing the relation.
    let exp = match c.get("expect") {
        Some(ej) => Some(parse_order_expect(ej)?),
        None => None,
    };
    let rel = parse_bit_matrix(req(c, "matrix", "order")?, "order.matrix")?;
    let n = rel.n();

    if let Some(ref e) = exp {
        if (e.linear_extensions.is_some() || e.max_antichains.is_some()) && n > MAX_SUBSET_N {
            return Err(DiscreteErr::Skip(format!(
                "order subset enumeration for n={n} exceeds work budget {MAX_SUBSET_N}"
            )));
        }
        if e.automorphisms.is_some() && n > MAX_PERM_N {
            return Err(DiscreteErr::Skip(format!(
                "order automorphism enumeration for n={n} exceeds work budget {MAX_PERM_N}"
            )));
        }
    }

    let po = if kind == "strict" {
        StrictOrder::strict_order(rel)?.to_reflexive()
    } else {
        Order::order(rel)?
    };

    let height = po.height()?.value();
    let width = orders::width(&po);
    let links = orders::links(&po)?.len();
    let bd_action = orders::bd_action(&po)?;
    let linext = if exp.as_ref().is_some_and(|e| e.linear_extensions.is_some()) {
        Some(orders::n_linext(&po)?)
    } else {
        None
    };
    let max_ac = if exp.as_ref().is_some_and(|e| e.max_antichains.is_some()) {
        Some(orders::max_antichains(&po)?.len())
    } else {
        None
    };
    let auts = if exp.as_ref().is_some_and(|e| e.automorphisms.is_some()) {
        Some(orders::aut_count(&po)?)
    } else {
        None
    };
    let ord_frac = if exp.as_ref().is_some_and(|e| e.ordering_fraction.is_some()) {
        Some(orders::ordering_fraction(&po)?)
    } else {
        None
    };

    let mut fields = vec![
        "\"method\":\"order\"".to_string(),
        format!("\"kind\":{}", json_string(kind)),
        format!("\"n\":{n}"),
        format!("\"height\":{height}"),
        format!("\"width\":{width}"),
        format!("\"links\":{links}"),
        format!("\"bd_action\":{bd_action}"),
    ];
    if let Some(v) = linext {
        fields.push(format!("\"linear_extensions\":{v}"));
    }
    if let Some(v) = max_ac {
        fields.push(format!("\"max_antichains\":{v}"));
    }
    if let Some(v) = auts {
        fields.push(format!("\"automorphisms\":{v}"));
    }
    if let Some(v) = ord_frac {
        fields.push(format!("\"ordering_fraction\":{}", json_string(&v.to_string())));
    }
    let report_json = format!("{{{}}}", fields.join(","));

    if let Some(e) = exp {
        if let Some(want) = e.height {
            if height != want {
                return Ok(DiscreteOk {
                    verdict: "reject",
                    reason: format!("order height is {height}, expected {want}"),
                    report_json,
                });
            }
        }
        if let Some(want) = e.width {
            if u128::try_from(width).unwrap_or(u128::MAX) != want {
                return Ok(DiscreteOk {
                    verdict: "reject",
                    reason: format!("order width is {width}, expected {want}"),
                    report_json,
                });
            }
        }
        if let Some(want) = e.links {
            if u128::try_from(links).unwrap_or(u128::MAX) != want {
                return Ok(DiscreteOk {
                    verdict: "reject",
                    reason: format!("order links count is {links}, expected {want}"),
                    report_json,
                });
            }
        }
        if let Some(want) = e.bd_action {
            if bd_action != want {
                return Ok(DiscreteOk {
                    verdict: "reject",
                    reason: format!("order bd_action is {bd_action}, expected {want}"),
                    report_json,
                });
            }
        }
        if let Some(want) = e.linear_extensions {
            if linext != Some(want) {
                return Ok(DiscreteOk {
                    verdict: "reject",
                    reason: format!("order linear_extensions is {}, expected {want}", linext.unwrap_or(0)),
                    report_json,
                });
            }
        }
        if let Some(want) = e.max_antichains {
            if max_ac.and_then(|v| u128::try_from(v).ok()) != Some(want) {
                return Ok(DiscreteOk {
                    verdict: "reject",
                    reason: format!("order max_antichains is {}, expected {want}", max_ac.unwrap_or(0)),
                    report_json,
                });
            }
        }
        if let Some(want) = e.automorphisms {
            if auts != Some(want) {
                return Ok(DiscreteOk {
                    verdict: "reject",
                    reason: format!("order automorphisms is {}, expected {want}", auts.unwrap_or(0)),
                    report_json,
                });
            }
        }
        if let Some(want) = e.ordering_fraction {
            if ord_frac != Some(want) {
                return Ok(DiscreteOk {
                    verdict: "reject",
                    reason: format!(
                        "order ordering_fraction is {}, expected {want}",
                        ord_frac.map(|r| r.to_string()).unwrap_or_default()
                    ),
                    report_json,
                });
            }
        }
    }

    Ok(DiscreteOk {
        verdict: "pass",
        reason: "order certified and verified exactly by the kernel".to_string(),
        report_json,
    })
}

fn check_chromo(c: &J) -> R<DiscreteOk> {
    closed(c, &["method", "op", "a", "b", "expect"], "chromo")?;
    let op = str_req(req(c, "op", "chromo")?, "chromo.op")?;
    let a = rat_vec(req(c, "a", "chromo")?, "chromo.a")?;
    let b = rat_vec(req(c, "b", "chromo")?, "chromo.b")?;

    let val = match op {
        "Q_b" => chromo::Q_b(&a, &b)?,
        "Q_r" => chromo::Q_r(&a, &b)?,
        "Q_g" => chromo::Q_g(&a, &b)?,
        "s_b" => chromo::s_b(&a, &b)?,
        "s_r" => chromo::s_r(&a, &b)?,
        "s_g" => chromo::s_g(&a, &b)?,
        "q_h" => chromo::q_h(&a, &b)?,
        "S_h" => chromo::S_h(&a, &b)?,
        "sline_b" => chromo::sline(Colour::B, &a, &b)?,
        "sline_r" => chromo::sline(Colour::R, &a, &b)?,
        "sline_g" => chromo::sline(Colour::G, &a, &b)?,
        "det2" => chromo::det2(&a, &b)?,
        other => {
            return fmt_err(format!(
                "chromo.op must be one of Q_b, Q_r, Q_g, s_b, s_r, s_g, q_h, S_h, sline_b, sline_r, sline_g, det2 (got '{other}')"
            ));
        }
    };

    let report_json = format!(
        "{{\"method\":\"chromo\",\"op\":{},\"value\":{}}}",
        json_string(op),
        json_string(&val.to_string()),
    );

    if let Some(exp_j) = c.get("expect") {
        let want = rat(exp_j, "chromo.expect")?;
        if val == want {
            Ok(DiscreteOk {
                verdict: "pass",
                reason: "chromogeometry claim verified exactly by the kernel".to_string(),
                report_json,
            })
        } else {
            Ok(DiscreteOk {
                verdict: "reject",
                reason: format!("chromo {op} is {val}, expected {want}"),
                report_json,
            })
        }
    } else {
        Ok(DiscreteOk {
            verdict: "pass",
            reason: "chromogeometry quantity computed exactly by the kernel".to_string(),
            report_json,
        })
    }
}
