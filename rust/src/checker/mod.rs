//! Unified, strictly versioned JSON claim checker for Granum (`spec: "0.5"`).
//!
//! Every request has the exact top-level shape `{"id": "...", "spec": "0.5", "check": {...}}`
//! and produces one single-line JSON verdict (`pass`, `reject`, `undetermined`, `skip`,
//! `format_error`, or `internal_error`) with an optional typed [`Report`].

pub mod discrete;
pub mod geometry;
pub mod json;
pub mod preservation;

use std::panic::{catch_unwind, AssertUnwindSafe};

use crate::{FormatError, KernelError};
use json::{json_string, no_floats, parse_json_strict, J};
use preservation::{CheckErr, Report};

/// Single accepted request spec version.
pub const SPEC_VERSION: &str = "0.5";

/// Kernel version tag emitted in CLI verdicts.
pub const KERNEL_VERSION: &str = "granum v0.5.1";

/// Single-line verdict returned by [`judge_claim_text`] and [`judge_with_report`].
#[derive(Debug, Clone)]
pub struct Out {
    /// Request ID (`null` when malformed before `id` is validated).
    pub id: Option<String>,
    /// One of `"pass"`, `"reject"`, `"undetermined"`, `"skip"`, `"format_error"`, `"internal_error"`.
    pub verdict: &'static str,
    /// Optional typed kernel error tag (e.g. `"Overflow"`, `"CertificateInvalid[coarsen-order]"`).
    pub tag: Option<String>,
    /// Human-readable explanation.
    pub reason: String,
    /// Always `false` for complete decisions, format errors, and precondition blocks.
    pub partial: bool,
    /// Serialized typed preservation report (`null` when no report is emitted).
    pub report_json: Option<String>,
}

impl Out {
    /// Construct an `Out` with no tag and no report.
    pub fn new(verdict: &'static str, reason: impl Into<String>) -> Self {
        Out {
            id: None,
            verdict,
            tag: None,
            reason: reason.into(),
            partial: false,
            report_json: None,
        }
    }

    /// CLI exit code: `0` judged (`pass`/`reject`/`undetermined`), `2` `format_error`, `3` `skip`, `4` `internal_error`.
    pub fn exit_code(&self) -> i32 {
        match self.verdict {
            "pass" | "reject" | "undetermined" => 0,
            "format_error" => 2,
            "skip" => 3,
            _ => 4,
        }
    }

    /// Render as one compact JSON line (no embedded newlines).
    pub fn line(&self) -> String {
        let opt_str = |s: &Option<String>| match s {
            Some(v) => json_string(v),
            None => "null".to_string(),
        };
        let rep = self.report_json.as_deref().unwrap_or("null");
        format!(
            "{{\"id\":{},\"partial\":{},\"verdict\":{},\"tag\":{},\"reason\":{},\"report\":{},\"kernel\":{}}}",
            opt_str(&self.id),
            self.partial,
            json_string(self.verdict),
            opt_str(&self.tag),
            json_string(&self.reason),
            rep,
            json_string(KERNEL_VERSION),
        )
    }
}

fn kernel_tag(e: &KernelError) -> String {
    match e.code.detail_tag() {
        Some(d) => format!("{}[{d}]", e.code.name()),
        None => e.code.name().to_string(),
    }
}

fn kernel_out(e: &KernelError) -> Out {
    let mut o = Out::new("reject", format!("kernel rejected the claim: {e}"));
    o.tag = Some(kernel_tag(e));
    o
}

fn format_out(f: &FormatError) -> Out {
    Out::new("format_error", format!("claim refused as malformed: {f}"))
}

fn panic_text(p: &(dyn std::any::Any + Send)) -> String {
    p.downcast_ref::<&str>()
        .map(|s| (*s).to_string())
        .or_else(|| p.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "unexpected internal panic".into())
}

fn judge_inner(root: &J) -> (Out, Option<Report>) {
    let Some(kv) = root.as_obj() else {
        return (Out::new("format_error", "input is not a JSON object"), None);
    };
    let id_val = root
        .get("id")
        .and_then(J::as_str)
        .filter(|s| !s.is_empty())
        .map(str::to_string);

    let with_id = |mut o: Out, r: Option<Report>| -> (Out, Option<Report>) {
        o.id = id_val.clone();
        (o, r)
    };

    // Strict top-level envelope: exactly {"id", "spec", "check"}.
    for (k, _) in kv {
        if !matches!(k.as_str(), "id" | "spec" | "check") {
            return with_id(
                format_out(&FormatError::new(format!("unexpected top-level key '{k}'"))),
                None,
            );
        }
    }
    if id_val.is_none() {
        return with_id(
            format_out(&FormatError::new("top-level 'id' must be a non-empty string")),
            None,
        );
    }
    let Some(spec) = root.get("spec").and_then(J::as_str) else {
        return with_id(
            format_out(&FormatError::new("top-level 'spec' must be a string")),
            None,
        );
    };
    let Some(check_obj) = root.get("check").filter(|c| matches!(c, J::Obj(_))) else {
        return with_id(
            format_out(&FormatError::new("top-level 'check' must be a JSON object")),
            None,
        );
    };
    if let Err(msg) = no_floats(root, "request") {
        return with_id(format_out(&FormatError::new(msg)), None);
    }
    let Some(method) = check_obj.get("method").and_then(J::as_str) else {
        return with_id(
            format_out(&FormatError::new("check.method must be a string")),
            None,
        );
    };

    if spec != SPEC_VERSION {
        return with_id(Out::new("skip", format!("unsupported spec version '{spec}'")), None);
    }

    match method {
        "determines" | "endpoints" | "commutes" | "direct_support" | "truncate" | "rescale" => {
            match preservation::check(check_obj) {
                Ok(rep) => {
                    let holds = rep.holds();
                    let pass_msg = match rep {
                        Report::Truncate { .. } | Report::Rescale { .. } => {
                            "preservation claim verified on the declared finite samples"
                        }
                        _ => "preservation claim verified exactly by the kernel",
                    };
                    let mut o = if holds {
                        Out::new("pass", pass_msg)
                    } else {
                        Out::new("reject", "preservation claim refuted with canonical witness")
                    };
                    o.report_json = Some(rep.to_json());
                    with_id(o, Some(rep))
                }
                Err(CheckErr::Format(f)) => with_id(format_out(&f), None),
                Err(CheckErr::Kernel(e)) => with_id(kernel_out(&e), None),
                Err(CheckErr::Skip(why)) => with_id(Out::new("skip", why), None),
            }
        }
        "estimate" | "order" | "chromo" => match discrete::check(check_obj) {
            Ok(ok) => {
                let mut o = Out::new(ok.verdict, ok.reason);
                o.report_json = Some(ok.report_json);
                with_id(o, None)
            }
            Err(discrete::DiscreteErr::Format(f)) => with_id(format_out(&f), None),
            Err(discrete::DiscreteErr::Kernel(e)) => with_id(kernel_out(&e), None),
            Err(discrete::DiscreteErr::Skip(why)) => with_id(Out::new("skip", why), None),
        },
        "symmetry" | "transport" | "abstraction" => match geometry::check(check_obj) {
            Ok(()) => with_id(Out::new("pass", "claim verified exactly by the kernel"), None),
            Err(geometry::GeomErr::Format(f)) => with_id(format_out(&f), None),
            Err(geometry::GeomErr::Kernel(e)) => with_id(kernel_out(&e), None),
            Err(geometry::GeomErr::Mismatch(m)) => {
                with_id(Out::new("reject", format!("the kernel's exact result differs from the claim: {m}")), None)
            }
            Err(geometry::GeomErr::Skip(why)) => with_id(Out::new("skip", why), None),
        },
        _ => with_id(
            Out::new("skip", format!("method '{method}' is not supported under spec '{spec}'")),
            None,
        ),
    }
}

/// Judge a single JSON request and return both the CLI [`Out`] record and any
/// typed preservation [`Report`].
pub fn judge_with_report(text: &str) -> (Out, Option<Report>) {
    let res = catch_unwind(AssertUnwindSafe(|| {
        let parsed = match parse_json_strict(text) {
            Ok(v) => v,
            Err(msg) => {
                return (
                    Out::new("format_error", format!("input is not valid JSON: {msg}")),
                    None,
                );
            }
        };
        judge_inner(&parsed)
    }));
    res.unwrap_or_else(|p| {
        (
            Out::new("internal_error", format!("internal checker panic: {}", panic_text(p.as_ref()))),
            None,
        )
    })
}

/// Judge a single JSON request and return the CLI [`Out`] record (with serialized `report`).
pub fn judge_claim_text(text: &str) -> Out {
    judge_with_report(text).0
}
