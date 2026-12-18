//! Unified claim checker module (`algebra` + `causal` halves) shared by the
//! conformance tests and the `granum_check` CLI binary.
//!
//! Routing between halves is strictly semantic (§4.1): non-semantic metadata
//! (`area`, `source`, `id`, `title`, `claim`, `notes`) is never inspected.
#![allow(missing_docs)]

pub mod algebra;
pub mod causal;
pub mod common;
pub mod v03;

use std::panic::{catch_unwind, AssertUnwindSafe};

use crate::{ErrorCode, EstDetail, FormatError, KernelError};
use common::{parse_json_strict, with_spec, SpecMode, J};

pub const KERNEL_VERSION: &str = "granum v0.3.2";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SuiteHalf {
    Wildberger,
    Causal,
}

impl SuiteHalf {
    pub fn name(self) -> &'static str {
        match self {
            SuiteHalf::Wildberger => "wildberger",
            SuiteHalf::Causal => "causal",
        }
    }
}

/// One line of `granum_check` output.
#[derive(Debug, Clone)]
pub struct Out {
    pub verdict: &'static str,
    pub tag: Option<String>,
    pub path: Option<String>,
    pub reason: String,
    pub matches_expected: Option<bool>,
    pub expected: Option<String>,
    pub partial: bool,
    pub id: Option<String>,
    pub suite: Option<SuiteHalf>,
}

impl Out {
    pub fn new(verdict: &'static str, reason: impl Into<String>) -> Out {
        Out {
            verdict,
            tag: None,
            path: None,
            reason: reason.into(),
            matches_expected: None,
            expected: None,
            partial: false,
            id: None,
            suite: None,
        }
    }

    pub fn exit_code(&self) -> i32 {
        match self.verdict {
            "format_error" => 2,
            "skip" => 3,
            "internal_error" => 4,
            _ => 0,
        }
    }

    pub fn line(&self) -> String {
        let me = self.matches_expected.map_or("null", |b| if b { "true" } else { "false" });
        format!(
            "{{\"verdict\":{},\"tag\":{},\"path\":{},\"reason\":{},\"matches_expected\":{},\"expected\":{},\"partial\":{},\"id\":{},\"suite\":{},\"kernel\":{}}}",
            esc(self.verdict),
            opt(self.tag.as_deref()),
            opt(self.path.as_deref()),
            esc(&short(&self.reason)),
            me,
            opt(self.expected.as_deref()),
            self.partial,
            opt(self.id.as_deref()),
            opt(self.suite.map(SuiteHalf::name)),
            esc(KERNEL_VERSION)
        )
    }
}

fn esc(s: &str) -> String {
    let mut o = String::with_capacity(s.len().saturating_add(2));
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            c if u32::from(c) < 0x20 => o.push_str(&format!("\\u{:04x}", u32::from(c))),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

fn opt(s: Option<&str>) -> String {
    s.map_or_else(|| "null".to_string(), esc)
}

fn short(s: &str) -> String {
    const MAX: usize = 300;
    if s.chars().count() <= MAX {
        s.to_string()
    } else {
        let mut t: String = s.chars().take(MAX).collect();
        t.push('…');
        t
    }
}

fn kernel_out(e: &KernelError) -> Out {
    let undet = e.code == ErrorCode::EstimateAsExact(Some(EstDetail::Undetermined));
    let mut o = Out::new(
        if undet { "undetermined" } else { "reject" },
        if undet {
            format!("comparison is undetermined at the declared bounds: {e}")
        } else {
            format!("kernel rejected the claim: {e}")
        },
    );
    o.tag = Some(e.code.to_string());
    o.path = common::error_path(e).map(|p| p.join("."));
    o
}

fn mismatch_out(m: &str) -> Out {
    Out::new("reject", format!("the kernel's exact result differs from the claim: {m}"))
}

fn format_out(f: &FormatError) -> Out {
    Out::new("format_error", format!("claim refused as malformed: {}", f.message))
}

fn alg_out(r: &algebra::R<bool>) -> Out {
    use algebra::Fail;
    match r {
        Ok(true) => Out::new("pass", "claim verified exactly by the kernel"),
        Ok(false) => {
            let mut o = Out::new("skip", "partially checked: numeric parts pass; symbolic certificate not checked");
            o.partial = true;
            o
        }
        Err(Fail::Unsupported(why)) => Out::new("skip", format!("not supported by this kernel: {why}")),
        Err(Fail::Kernel(e)) => kernel_out(e),
        Err(Fail::Mismatch(m)) => mismatch_out(m),
        Err(Fail::Format(f)) => format_out(f),
    }
}

fn judge_algebra(e: &J) -> Out {
    if e.get("expect_format_error").is_some() {
        let want = e.get("expect_format_error").map(J::str).unwrap_or("").to_string();
        let r = algebra::judge_format_test(e);
        let mut o = alg_out(&r);
        o.matches_expected = Some(matches!(&r, Err(algebra::Fail::Format(_))));
        o.expected = Some(format!("FormatError: {want}"));
        return o;
    }
    let outer = algebra::judge_entry(e);
    let c = e.get("check");
    if c.and_then(|c| c.get("method")).map(J::str) != Some("reject") {
        return alg_out(&outer);
    }
    let want = c.and_then(|c| c.get("expect_error")).map(J::str).unwrap_or("").to_string();
    let detail = c.and_then(|c| c.get("expect_detail")).map(J::str);
    let mut o = match &outer {
        Err(algebra::Fail::Format(_) | algebra::Fail::Unsupported(_)) => alg_out(&outer),
        _ => match c.and_then(|c| c.get("inner")) {
            Some(inner) => alg_out(&algebra::check(inner)),
            None => alg_out(&outer),
        },
    };
    if o.verdict == "pass" {
        o.reason = "the kernel accepted the inner claim (no error raised)".into();
    }
    o.matches_expected = match &outer {
        Ok(_) => Some(true),
        Err(algebra::Fail::Unsupported(_)) => None,
        Err(_) => Some(false),
    };
    o.expected = (!want.is_empty()).then(|| detail.map_or_else(|| want.clone(), |d| format!("{want}[{d}]")));
    o
}

fn cau_out(r: &causal::R<()>) -> Out {
    use causal::Fail;
    match r {
        Ok(()) => Out::new("pass", "claim verified exactly by the kernel"),
        Err(Fail::K(e) | Fail::KS(e, _)) => kernel_out(e),
        Err(Fail::M(m)) => mismatch_out(m),
        Err(Fail::F(f)) => format_out(f),
        Err(Fail::U(u)) => Out::new("skip", format!("unsupported: {u}")),
    }
}

fn judge_causal(e: &J) -> Out {
    if e.get("expect_format_error").is_some() {
        let want = e.get("expect_format_error").map(J::str).unwrap_or("").to_string();
        let r = causal::judge_format_test(e);
        let mut o = cau_out(&r);
        o.matches_expected = Some(matches!(&r, Err(causal::Fail::F(f)) if f.matches(&want)));
        o.expected = Some(format!("FormatError: {want}"));
        return o;
    }
    let outer = causal::judge_entry(e);
    let c = e.get("check");
    if c.and_then(|c| c.get("method")).map(J::str) != Some("reject") {
        return cau_out(&outer);
    }
    let want = c.and_then(|c| c.get("expect_error")).map(J::str).unwrap_or("").to_string();
    let detail = c.and_then(|c| c.get("expect_detail")).map(J::str);
    let mut o = match &outer {
        Err(causal::Fail::F(_) | causal::Fail::U(_)) => cau_out(&outer),
        _ => match c.and_then(|c| c.get("inner")) {
            Some(inner) => cau_out(&causal::check(inner)),
            None => cau_out(&outer),
        },
    };
    if o.verdict == "pass" {
        o.reason = "the kernel accepted the inner claim (no error raised)".into();
    }
    o.matches_expected = match &outer {
        Ok(_) => Some(true),
        Err(causal::Fail::U(_)) => None,
        Err(_) => Some(false),
    };
    o.expected = (!want.is_empty()).then(|| detail.map_or_else(|| want.clone(), |d| format!("{want}[{d}]")));
    o
}

fn judge_v03(e: &J, payload: &J) -> Out {
    if e.get("expect_format_error").is_some() {
        let want = e.get("expect_format_error").map(J::str).unwrap_or("").to_string();
        let r = if let Err(m) = common::no_floats(e, "entry") {
            Err(algebra::Fail::Format(FormatError::new(m)))
        } else {
            v03::check(payload)
        };
        let mut o = alg_out(&r);
        o.matches_expected = Some(matches!(&r, Err(algebra::Fail::Format(_))));
        o.expected = Some(format!("FormatError: {want}"));
        return o;
    }
    if let Err(m) = common::no_floats(e, "entry") {
        return format_out(&FormatError::new(m));
    }
    let outer = v03::check(payload);
    if payload.get("method").map(J::str) != Some("reject") {
        return alg_out(&outer);
    }
    let want = payload.get("expect_error").map(J::str).unwrap_or("").to_string();
    let detail = payload.get("expect_detail").map(J::str);
    let mut o = match &outer {
        Err(algebra::Fail::Format(_) | algebra::Fail::Unsupported(_)) => alg_out(&outer),
        _ => match payload.get("inner") {
            Some(inner) => alg_out(&v03::check(inner)),
            None => alg_out(&outer),
        },
    };
    if o.verdict == "pass" {
        o.reason = "the kernel accepted the inner claim (no error raised)".into();
    }
    o.matches_expected = match &outer {
        Ok(_) => Some(true),
        Err(algebra::Fail::Unsupported(_)) => None,
        Err(_) => Some(false),
    };
    o.expected = (!want.is_empty()).then(|| detail.map_or_else(|| want.clone(), |d| format!("{want}[{d}]")));
    o
}

// ----------------------------------------------------------------------------- semantic routing (§4.1)

/// Claim-level structural keys used exclusively by the causal-set half.
const CAUSAL_PROCESS_KEYS: &[&str] = &["model", "growth", "dynamics", "measure", "covariant_form"];
const CAUSAL_CLAIM_KEYS: &[&str] = &["expect_est", "expect_exact", "tags", "covariant_form"];

/// Expression built-ins used exclusively by the causal-set half.
const CAUSAL_FNS: &[&str] = &[
    "antichain_partition",
    "aut_cert",
    "aut_count",
    "avg_of_2d",
    "bd_action",
    "bound_interval",
    "chain_cover",
    "class_sums",
    "closure",
    "comparable_pairs",
    "count_2d",
    "count_labeled",
    "count_natural",
    "count_unlabeled",
    "eq12_vs_eq6",
    "eq_exact",
    "eq_rel",
    "est",
    "est_le",
    "exact_est",
    "exists_linext",
    "gamma_ratio",
    "icard",
    "interval",
    "is_2d",
    "is_lovely",
    "is_order",
    "is_strict",
    "lightcone",
    "links",
    "max_antichains",
    "maximal",
    "minimal",
    "mm_f",
    "mm_f_gamma",
    "mono",
    "n_linext",
    "nat_label",
    "natural_rel",
    "newborn_is_post",
    "nint",
    "nlinks",
    "order2d",
    "ordering_fraction",
    "pairs",
    "pasts_unchanged",
    "perm",
    "perm_reverse",
    "prob",
    "ranks",
    "reduction",
    "refl_rel",
    "rel",
    "rel_is_order",
    "rel_rows",
    "reverse",
    "size",
    "strict_order",
    "to_order",
    "top_maximal",
    "vpoly",
    "vpow2",
    "width",
];

fn has_causal_call(s: &str) -> bool {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while let Some(&b) = bytes.get(i) {
        if b.is_ascii_alphabetic() || b == b'_' {
            let st = i;
            while bytes
                .get(i)
                .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_')
            {
                i = i.saturating_add(1);
            }
            let name = s.get(st..i).unwrap_or("");
            let mut j = i;
            while bytes.get(j).is_some_and(u8::is_ascii_whitespace) {
                j = j.saturating_add(1);
            }
            if bytes.get(j) == Some(&b'(') && CAUSAL_FNS.contains(&name) {
                return true;
            }
        } else {
            i = i.saturating_add(1);
        }
    }
    false
}

/// Check only expression strings inside `let` RHS (`[name, expr]`) — never binder names.
fn let_has_causal_call(j: &J) -> bool {
    j.arr().iter().any(|item| match item {
        J::Arr(pair) => pair.get(1).is_some_and(|rhs| matches!(rhs, J::Str(s) if has_causal_call(s))),
        _ => false,
    })
}

/// Check expression strings inside a claim's `claims` / `nonzero` arrays.
fn expr_tree_has_causal_call(j: &J) -> bool {
    match j {
        J::Str(s) => has_causal_call(s),
        J::Arr(a) => a.iter().any(expr_tree_has_causal_call),
        _ => false,
    }
}

/// Check `inputs` values (never variable names) for causal expression calls or causal est records.
fn inputs_have_causal_marker(j: &J) -> bool {
    let J::Obj(kv) = j else {
        return false;
    };
    kv.iter().any(|(_, v)| match v {
        J::Str(s) => has_causal_call(s),
        J::Obj(_) => v.get("estimator").is_some(),
        _ => false,
    })
}

/// Check predicate `holds` expressions in process `invariant` / `live`.
fn predicate_has_causal_call(p: &J) -> bool {
    if let Some(J::Arr(hs)) = p.get("holds") {
        if hs.iter().any(|h| matches!(h, J::Str(s) if has_causal_call(s))) {
            return true;
        }
    }
    false
}

/// Method-aware semantic classifier: inspects only claim-level structural keys
/// and actual expression slots — never user variable names or free-text fields.
fn is_causal_payload(payload: &J) -> bool {
    let J::Obj(_) = payload else {
        return false;
    };
    let method = payload.get("method").map(J::str).unwrap_or("");
    match method {
        "process" => {
            // An algebra map/conservation process NEVER routes to causal,
            // even if a user variable happens to be named `model` or `growth`.
            if payload.get("conserved").is_some()
                || payload.get("base_value").is_some()
                || payload.get("step").and_then(|s| s.get("map")).is_some()
            {
                return false;
            }
            if CAUSAL_PROCESS_KEYS.iter().any(|k| payload.get(k).is_some()) {
                return true;
            }
            if let Some(step) = payload.get("step") {
                if matches!(step, J::Str(_)) || step.get("rule").is_some() {
                    return true;
                }
            }
            if payload
                .get("certificate")
                .and_then(|c| c.get("exhaustive"))
                .and_then(|ex| ex.get("states_k_max"))
                .is_some()
            {
                return true;
            }
            if let Some(lv) = payload.get("live") {
                if lv.get("states_k_max").is_some()
                    || lv.get("predicate").is_some_and(predicate_has_causal_call)
                    || lv.get("psi").is_some()
                {
                    return true;
                }
            }
            if let Some(inv) = payload.get("invariant") {
                let has_causal_inv = match inv {
                    J::Arr(items) => items.iter().any(|it| {
                        it.get("predicate").is_some_and(predicate_has_causal_call)
                            || predicate_has_causal_call(it)
                    }),
                    J::Obj(_) => {
                        inv.get("predicate").is_some_and(predicate_has_causal_call)
                            || predicate_has_causal_call(inv)
                    }
                    _ => false,
                };
                if has_causal_inv {
                    return true;
                }
            }
            false
        }
        "compute" => {
            CAUSAL_CLAIM_KEYS.iter().any(|k| payload.get(k).is_some())
                || payload.get("let").is_some_and(let_has_causal_call)
                || payload.get("inputs").is_some_and(inputs_have_causal_marker)
        }
        "identity" => {
            CAUSAL_CLAIM_KEYS.iter().any(|k| payload.get(k).is_some())
                || payload.get("inputs").is_some()
                || payload.get("let").is_some_and(let_has_causal_call)
                || payload.get("claims").is_some_and(expr_tree_has_causal_call)
        }
        "order" | "conv_pair" => {
            CAUSAL_CLAIM_KEYS.iter().any(|k| payload.get(k).is_some())
                || payload.get("let").is_some_and(|l| !l.arr().is_empty())
                || ["R", "P", "S", "strict_form"]
                    .iter()
                    .any(|k| payload.get(k).is_some_and(|v| matches!(v, J::Str(s) if has_causal_call(s))))
        }
        "reject" => payload.get("inner").is_some_and(is_causal_payload),
        "all" => payload.get("checks").is_some_and(|cs| cs.arr().iter().any(is_causal_payload)),
        _ => false,
    }
}

/// Validate that a top-level submission has one unambiguous claim envelope and
/// return the inner claim payload.
fn extract_payload(e: &J) -> Result<&J, FormatError> {
    let has_entry = e.get("entry").is_some();
    let has_check = e.get("check").is_some();
    let has_method = e.get("method").is_some();
    let count = usize::from(has_entry)
        .saturating_add(usize::from(has_check))
        .saturating_add(usize::from(has_method));
    if count > 1 {
        return Err(FormatError::new(
            "ambiguous claim envelope: submission may contain at most one of 'entry', 'check', or top-level 'method'",
        ));
    }
    if let Some(ent) = e.get("entry") {
        if e.get("expect_format_error").is_none() {
            return Err(FormatError::new(
                "top-level 'entry' wrapper is only valid in format tests (with 'expect_format_error')",
            ));
        }
        if !matches!(ent, J::Obj(_)) {
            return Err(FormatError::new("entry must be a JSON object"));
        }
        if ent.get("entry").is_some()
            || (ent.get("check").is_some() && ent.get("method").is_some())
        {
            return Err(FormatError::new("ambiguous nested claim inside 'entry'"));
        }
        return Ok(ent.get("check").unwrap_or(ent));
    }
    Ok(e.get("check").unwrap_or(e))
}

/// Dispatch one claim payload (used for per-child evaluation of `method: "all"`).
fn judge_dispatched_claim(c: &J, explicit_half: Option<SuiteHalf>) -> Out {
    if v03::is_v03(c) {
        return alg_out(&v03::check(c));
    }
    if c.get("method").map(J::str) == Some("all") && explicit_half.is_none() {
        let Some(J::Arr(subs)) = c.get("checks") else {
            return format_out(&FormatError::new("all: 'checks' must be a non-empty array"));
        };
        if subs.is_empty() {
            return format_out(&FormatError::new("all: 'checks' must be non-empty"));
        }
        for sub in subs {
            let o = judge_dispatched_claim(sub, None);
            if o.verdict != "pass" {
                return o;
            }
        }
        return Out::new("pass", "claim verified exactly by the kernel");
    }
    let half = explicit_half.unwrap_or_else(|| {
        if is_causal_payload(c) {
            SuiteHalf::Causal
        } else {
            SuiteHalf::Wildberger
        }
    });
    match half {
        SuiteHalf::Wildberger => alg_out(&algebra::check(c)),
        SuiteHalf::Causal => cau_out(&causal::check(c)),
    }
}

/// Judge a top-level `method: "all"` entry with per-child semantic routing so
/// mixed algebra/causal/v0.3 children are each verified by their own interpreter.
fn judge_all_entry(e: &J, payload: &J) -> Out {
    if let Err(m) = common::v02_envelope(e) {
        return format_out(&FormatError::new(m));
    }
    if let Err(m) = common::no_floats(e, "entry") {
        return format_out(&FormatError::new(m));
    }
    if let Err(m) = common::closed_objects(payload) {
        return format_out(&FormatError::new(m));
    }
    judge_dispatched_claim(payload, None)
}

/// Route a claim strictly from its semantic `check` payload (§4.1: non-semantic
/// metadata such as `area`, `source`, `id`, `title`, and `notes` is ignored).
pub fn detect_half(e: &J) -> SuiteHalf {
    let target = e.get("entry").unwrap_or(e);
    let payload = target.get("check").unwrap_or(target);
    if is_causal_payload(payload) {
        SuiteHalf::Causal
    } else {
        SuiteHalf::Wildberger
    }
}

fn panic_text(p: &(dyn std::any::Any + Send)) -> String {
    p.downcast_ref::<&str>()
        .map(|s| (*s).to_string())
        .or_else(|| p.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "unexpected internal panic".into())
}

/// Judge a single JSON claim string under v0.2 rules.
///
/// - Malformed JSON returns `"format_error"` (exit code 2) without panicking.
/// - Unexpected internal panics return `"internal_error"` (exit code 4), never
///   masked as `"format_error"`.
pub fn judge_claim_text(text: &str, explicit_half: Option<SuiteHalf>) -> Out {
    let e = match parse_json_strict(text) {
        Ok(J::Obj(kv)) => J::Obj(kv),
        Ok(_) => return Out::new("format_error", "input is not a JSON object (expected one suite entry)"),
        Err(m) => return Out::new("format_error", format!("input is not valid JSON: {m}")),
    };
    let id = e.get("id").map(|i| i.str().to_string()).filter(|s| !s.is_empty());
    let payload = match extract_payload(&e) {
        Ok(p) => p,
        Err(f) => {
            let mut o = format_out(&f);
            o.id = id;
            return o;
        }
    };
    if v03::is_v03(payload) {
        let judged = catch_unwind(AssertUnwindSafe(|| with_spec(SpecMode::V02, || judge_v03(&e, payload))));
        let mut o = judged.unwrap_or_else(|p| Out::new("internal_error", format!("internal checker panic: {}", panic_text(p.as_ref()))));
        o.id = id;
        o.suite = Some(explicit_half.unwrap_or(SuiteHalf::Wildberger));
        return o;
    }
    // Per-child dispatch for top-level `method: "all"` when no explicit suite is forced
    // and not a format test.
    if explicit_half.is_none()
        && e.get("expect_format_error").is_none()
        && payload.get("method").map(J::str) == Some("all")
    {
        let half = detect_half(&e);
        let judged = catch_unwind(AssertUnwindSafe(|| with_spec(SpecMode::V02, || judge_all_entry(&e, payload))));
        let mut o = judged.unwrap_or_else(|p| Out::new("internal_error", format!("internal checker panic: {}", panic_text(p.as_ref()))));
        o.id = id;
        o.suite = Some(half);
        return o;
    }
    let half = explicit_half.unwrap_or_else(|| detect_half(&e));
    let judged = catch_unwind(AssertUnwindSafe(|| {
        with_spec(SpecMode::V02, || match half {
            SuiteHalf::Wildberger => judge_algebra(&e),
            SuiteHalf::Causal => judge_causal(&e),
        })
    }));
    let mut o = judged.unwrap_or_else(|p| Out::new("internal_error", format!("internal checker panic: {}", panic_text(p.as_ref()))));
    o.id = id;
    o.suite = Some(half);
    o
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn malformed_json_and_expressions_are_format_error_not_internal_error() {
        let out = judge_claim_text("{not valid json", None);
        assert_eq!(out.verdict, "format_error");
        assert_eq!(out.exit_code(), 2);

        let trailing = judge_claim_text("{\"id\": \"X\"} extra", None);
        assert_eq!(trailing.verdict, "format_error");
        assert_eq!(trailing.exit_code(), 2);

        // Malformed expression string must NOT panic into internal_error (exit 4).
        let bad_expr = r#"{
            "id": "BAD-EXPR",
            "kind": "exact",
            "check": {
                "method": "compute",
                "let": [["x", "1 + "]],
                "expect": {"x": 2}
            }
        }"#;
        let out_e = judge_claim_text(bad_expr, None);
        assert_ne!(out_e.verdict, "internal_error", "malformed expr panicked: {}", out_e.reason);
        assert_ne!(out_e.exit_code(), 4);

        // Unknown key ("claims") on a compute check must be rejected as format_error (not vacuous pass).
        let typo = r#"{
            "id": "TYPO-COMPUTE",
            "kind": "exact",
            "check": {
                "method": "compute",
                "inputs": {"Q1": 9, "Q2": 16},
                "claims": [["Q1 + Q2", "999"]]
            }
        }"#;
        let out_t = judge_claim_text(typo, None);
        assert_eq!(out_t.verdict, "format_error", "reason: {}", out_t.reason);
        assert_eq!(out_t.exit_code(), 2);
    }

    #[test]
    fn routing_ignores_non_semantic_metadata_and_evaluates_claims() {
        // Real algebra compute claim with causal metadata (`area` + `source`).
        let wild_scrambled = r#"{
            "id": "RT-SCRAMBLED",
            "kind": "exact",
            "area": "order-basics",
            "source": [{"ref": "RS99", "where": "s1"}],
            "check": {
                "method": "compute",
                "inputs": {"Q1": 9, "Q2": 16, "Q3": 25},
                "let": [["s", "Q1 + Q2"]],
                "expect": {"s": 25}
            }
        }"#;
        let out_w = judge_claim_text(wild_scrambled, None);
        assert_eq!(out_w.suite, Some(SuiteHalf::Wildberger));
        assert_eq!(out_w.verdict, "pass", "reason: {}", out_w.reason);

        // Same claim with a FALSE expectation must be rejected (proving evaluation actually ran).
        let wild_false = wild_scrambled.replace(r#"{"s": 25}"#, r#"{"s": 26}"#);
        assert_eq!(judge_claim_text(&wild_false, None).verdict, "reject");

        // Real causal compute claim with algebra metadata (`area` + `source`).
        let causal_scrambled = r#"{
            "id": "CS-SCRAMBLED",
            "kind": "exact",
            "area": "rational-trigonometry",
            "source": [{"ref": "W-CHROMO", "where": "p.1"}],
            "check": {
                "method": "compute",
                "let": [["ok", "rel_is_order(refl_rel(3, [[0,1],[1,2],[0,2]]))"]],
                "expect": {"ok": true}
            }
        }"#;
        let out_c = judge_claim_text(causal_scrambled, None);
        assert_eq!(out_c.suite, Some(SuiteHalf::Causal));
        assert_eq!(out_c.verdict, "pass", "reason: {}", out_c.reason);

        // Same causal claim with a FALSE expectation must be rejected.
        let causal_false = causal_scrambled.replace(r#"{"ok": true}"#, r#"{"ok": false}"#);
        assert_eq!(judge_claim_text(&causal_false, None).verdict, "reject");
    }

    #[test]
    fn causal_sym_division_requires_nonzero_and_negative_power_reciprocates() {
        // x / x = 1 without nonzero: ["x"] must be rejected with DivisionByZero.
        let bad_div = r#"{
            "id": "CS-DIV-NO-NZ",
            "kind": "exact",
            "check": {
                "method": "identity",
                "vars": ["x"],
                "claims": [["x / x", "1"]]
            }
        }"#;
        let out_d = judge_claim_text(bad_div, Some(SuiteHalf::Causal));
        assert_eq!(out_d.verdict, "reject", "reason: {}", out_d.reason);
        assert_eq!(out_d.tag.as_deref(), Some("DivisionByZero"));

        // x^(-2) must NOT silently equal 1.
        let bad_pow = r#"{
            "id": "CS-NEG-POW",
            "kind": "exact",
            "check": {
                "method": "identity",
                "vars": ["x"],
                "nonzero": ["x"],
                "claims": [["x^(-2)", "1"]]
            }
        }"#;
        let out_p = judge_claim_text(bad_pow, Some(SuiteHalf::Causal));
        assert_eq!(out_p.verdict, "reject", "reason: {}", out_p.reason);
    }
}
