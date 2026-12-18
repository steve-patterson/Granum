//! Regression tests for the 44 v0.3.1 review cases (`RV-01..RV-44`), the 4 compass
//! symmetry-vs-dynamics examples (`EX-01..EX-04`), schema JSON syntax validation,
//! and scoped semantic-routing guarantees.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing, clippy::panic)]

use std::path::Path;

use granum_kernel::checker::common::parse_json_strict;
use granum_kernel::checker::judge_claim_text;

#[test]
fn review_cases_rv01_to_rv44() {
    let dir = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../tests/review_cases"));
    let manifest_raw = std::fs::read_to_string(dir.join("manifest.json")).unwrap();
    let manifest = parse_json_strict(&manifest_raw).unwrap();
    let rows = manifest.arr();
    assert_eq!(rows.len(), 44, "manifest must list all 44 review cases");

    // Exact pinned (verdict, tag) for every case RV-01..RV-44.
    let expected: &[(&str, &str, Option<&str>)] = &[
        ("RV-01", "reject", Some("InvariantFails")),
        ("RV-02", "reject", Some("InvariantFails")),
        ("RV-03", "pass", None),
        ("RV-04", "pass", None),
        ("RV-05", "reject", Some("InvariantFails")),
        ("RV-06", "pass", None),
        ("RV-07", "reject", Some("CertificateInvalid[sym-form]")),
        ("RV-08", "pass", None),
        ("RV-09", "format_error", None),
        ("RV-10", "reject", Some("Overflow")),
        ("RV-11", "reject", Some("Overflow")),
        ("RV-12", "reject", Some("Overflow")),
        ("RV-13", "pass", None),
        ("RV-14", "reject", Some("NotInGrain")),
        ("RV-15", "pass", None),
        ("RV-16", "pass", None),
        ("RV-17", "format_error", None),
        ("RV-18", "format_error", None),
        ("RV-19", "format_error", None),
        ("RV-20", "reject", None),
        ("RV-21", "pass", None),
        ("RV-22", "reject", None),
        ("RV-23", "reject", None),
        ("RV-24", "pass", None),
        ("RV-25", "pass", None),
        ("RV-26", "reject", Some("InvariantFails")),
        ("RV-27", "reject", Some("CertificateInvalid[grid]")),
        ("RV-28", "format_error", None),
        ("RV-29", "reject", Some("CertificateInvalid[sos]")),
        ("RV-30", "pass", None),
        ("RV-31", "reject", Some("CertificateInvalid[congruence]")),
        ("RV-32", "pass", None),
        ("RV-33", "pass", None),
        ("RV-34", "reject", None),
        ("RV-35", "format_error", None),
        ("RV-36", "reject", Some("UndeclaredAbstraction")),
        ("RV-37", "pass", None),
        ("RV-38", "pass", None),
        ("RV-39", "reject", None),
        ("RV-40", "pass", None),
        ("RV-41", "pass", None),
        ("RV-42", "reject", Some("InvariantFails")),
        ("RV-43", "reject", Some("InvariantFails")),
        ("RV-44", "pass", None),
    ];
    assert_eq!(rows.len(), expected.len());

    for (row, (id, want_verdict, want_tag)) in rows.iter().zip(expected) {
        assert_eq!(row.get("id").unwrap().str(), *id);
        let raw = std::fs::read_to_string(dir.join(format!("{id}.json"))).unwrap();
        let out = judge_claim_text(&raw, None);

        // Verify against manifest's minimum acceptable verdict list and required_tag.
        let mins: Vec<&str> = row.get("minimum").unwrap().arr().iter().map(|v| v.str()).collect();
        assert!(
            mins.contains(&out.verdict),
            "{id}: verdict '{}' not in manifest minimum {mins:?}; reason: {}",
            out.verdict,
            out.reason
        );
        if let Some(req_tag) = row.get("required_tag").filter(|j| !matches!(j, granum_kernel::checker::common::J::Null)) {
            assert_eq!(out.tag.as_deref(), Some(req_tag.str()), "{id}: required_tag mismatch");
        }
        assert_eq!(out.id.as_deref(), Some(*id), "{id}: returned id mismatch");
        assert!(!out.partial, "{id}: unexpected partial result");

        // Exact pinned verdict and tag.
        assert_eq!(out.verdict, *want_verdict, "{id}: reason = {}", out.reason);
        assert_eq!(out.tag.as_deref(), *want_tag, "{id}: reason = {}", out.reason);
        let want_exit = match out.verdict {
            "pass" | "reject" | "undetermined" => 0,
            "format_error" => 2,
            "skip" => 3,
            _ => 4,
        };
        assert_eq!(out.exit_code(), want_exit, "{id}: exit code mismatch");
    }
}

#[test]
fn compass_symmetry_vs_dynamics_ex01_to_ex04() {
    let dir = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../tests/compass"));
    let expected: &[(&str, &str, Option<&str>)] = &[
        ("EX-01", "pass", None),
        ("EX-02", "reject", Some("CertificateInvalid[congruence]")),
        ("EX-03", "pass", None),
        ("EX-04", "pass", None),
    ];
    for (id, want_v, want_tag) in expected {
        let raw = std::fs::read_to_string(dir.join(format!("{id}.json"))).unwrap();
        let out = judge_claim_text(&raw, None);
        assert_eq!(out.id.as_deref(), Some(*id));
        assert_eq!(out.verdict, *want_v, "{id}: reason = {}", out.reason);
        assert_eq!(out.tag.as_deref(), *want_tag, "{id}: reason = {}", out.reason);
    }
}

#[test]
fn all_published_schemas_parse_strictly() {
    let root = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/.."));
    for rel in [
        "schemas/envelope_and_algebra.schema.json",
        "schemas/causal.schema.json",
        "schemas/granum_v0.3.schema.json",
        "rust/schema_v0.1.1.json",
    ] {
        let text = std::fs::read_to_string(root.join(rel)).unwrap_or_else(|e| panic!("failed to read {rel}: {e}"));
        let parsed = parse_json_strict(&text).unwrap_or_else(|e| panic!("invalid JSON in {rel}: {e}"));
        assert!(parsed.get("$schema").is_some(), "{rel} missing $schema");
    }
}

#[test]
fn scoped_routing_ignores_prose_and_variable_names() {
    // Naming a process variable `growth` or `dynamics` must NOT hijack routing to causal.
    let hijack_growth = r#"{
        "id": "ROUTE-01",
        "kind": "process",
        "check": {
            "method": "process",
            "state": ["growth"],
            "init": {"growth": "0"},
            "step": {"map": {"growth": "growth + 1"}},
            "conserved": "growth",
            "base_value": "0",
            "certificate": {"inductive": true}
        }
    }"#;
    let o = judge_claim_text(hijack_growth, None);
    assert_eq!(o.verdict, "reject", "reason: {}", o.reason);
    assert_eq!(o.tag.as_deref(), Some("InvariantFails"));

    // Competing top-level `method` and `check` is refused as format_error.
    let competing = r#"{
        "id": "ENV-01",
        "method": "symmetry",
        "check": {
            "method": "symmetry",
            "space": {"preset": "euclidean_2d"},
            "site": 0,
            "kind": "lattice",
            "generators": [[["1@1", 0], [0, "1@1"]]]
        }
    }"#;
    let o2 = judge_claim_text(competing, None);
    assert_eq!(o2.verdict, "format_error", "reason: {}", o2.reason);
}
