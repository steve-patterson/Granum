//! End-to-end integration tests for `estimate`, `order`, and `chromo` claims.
#![allow(clippy::unwrap_used, clippy::indexing_slicing, missing_docs)]

use std::io::Write;
use std::process::{Command, Stdio};

use granum_kernel::checker::judge_claim_text;
use granum_kernel::checker::json::parse_json_strict;

fn run_cli(input: &str) -> (i32, String) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_granum_check"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.as_mut().unwrap().write_all(input.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8(out.stdout).unwrap().trim().to_string(),
    )
}

#[test]
fn estimate_interval_exact_undetermined_and_uncertified_registry() {
    // Disjoint intervals: [1/4, 3/4] <= [1, 3/2] -> true (pass).
    let o = judge_claim_text(
        r#"{"id":"EST-1","spec":"0.5","check":{"method":"estimate","op":"le","lhs":{"value":"1/2","n":10,"interval":["1/4","3/4"]},"rhs":{"value":"5/4","n":10,"interval":[1,"3/2"]}}}"#,
    );
    assert_eq!(o.verdict, "pass");
    assert_eq!(o.exit_code(), 0);
    let rep = parse_json_strict(o.report_json.as_deref().unwrap()).unwrap();
    assert_eq!(rep.get("outcome").and_then(|v| v.as_str()), Some("true"));

    // Overlapping spans: [0, 1] < 1/2 -> undetermined (exit 0).
    let o2 = judge_claim_text(
        r#"{"id":"EST-2","spec":"0.5","check":{"method":"estimate","op":"lt","lhs":{"value":"1/2","n":20,"interval":[0,1]},"rhs":{"exact":"1/2"}}}"#,
    );
    assert_eq!(o2.verdict, "undetermined");
    assert_eq!(o2.exit_code(), 0);

    // Explicit expect: "undetermined" -> pass.
    let o3 = judge_claim_text(
        r#"{"id":"EST-3","spec":"0.5","check":{"method":"estimate","op":"lt","lhs":{"value":"1/2","n":20,"interval":[0,1]},"rhs":{"exact":"1/2"},"expect":"undetermined"}}"#,
    );
    assert_eq!(o3.verdict, "pass");

    // Uncertified registry estimator (`bernoulli`) -> EstimateAsExact.
    let o4 = judge_claim_text(
        r#"{"id":"EST-4","spec":"0.5","check":{"method":"estimate","op":"le","lhs":{"value":"1/2","n":100,"estimator":"bernoulli","params":["1/2"]},"rhs":{"exact":1}}}"#,
    );
    assert_eq!(o4.verdict, "reject");
    assert_eq!(o4.tag.as_deref(), Some("EstimateAsExact"));

    // Value outside interval -> CertificateInvalid[est-bound].
    let o5 = judge_claim_text(
        r#"{"id":"EST-5","spec":"0.5","check":{"method":"estimate","op":"le","lhs":{"value":2,"n":10,"interval":[0,1]},"rhs":{"exact":3}}}"#,
    );
    assert_eq!(o5.verdict, "reject");
    assert_eq!(o5.tag.as_deref(), Some("CertificateInvalid[est-bound]"));

    // Disallowed under spec 0.4 -> skip.
    let o6 = judge_claim_text(
        r#"{"id":"EST-6","spec":"0.4","check":{"method":"estimate","op":"le","lhs":{"exact":1},"rhs":{"exact":2}}}"#,
    );
    assert_eq!(o6.verdict, "skip");
}

#[test]
fn order_certifies_diamond_strict_invalid_and_enforces_work_budget() {
    // 4-element diamond poset: 0 < {1, 2} < 3.
    let diamond = r#"{"id":"ORD-1","spec":"0.5","check":{"method":"order","matrix":[[1,1,1,1],[0,1,0,1],[0,0,1,1],[0,0,0,1]],"expect":{"height":3,"width":2,"links":4,"bd_action":-6,"linear_extensions":2,"max_antichains":3,"automorphisms":2,"ordering_fraction":"5/6"}}}"#;
    let o = judge_claim_text(diamond);
    assert_eq!(o.verdict, "pass", "{}", o.reason);
    let rep = parse_json_strict(o.report_json.as_deref().unwrap()).unwrap();
    assert_eq!(rep.get("height").and_then(|v| v.as_u64()), Some(3));
    assert_eq!(rep.get("linear_extensions").and_then(|v| v.as_u64()), Some(2));
    assert_eq!(rep.get("ordering_fraction").and_then(|v| v.as_str()), Some("5/6"));

    // Strict diamond (diagonal all 0).
    let strict_d = r#"{"id":"ORD-2","spec":"0.5","check":{"method":"order","kind":"strict","matrix":[[0,1,1,1],[0,0,0,1],[0,0,0,1],[0,0,0,0]],"expect":{"height":3,"width":2}}}"#;
    assert_eq!(judge_claim_text(strict_d).verdict, "pass");

    // Non-transitive matrix -> CertificateInvalid[trans].
    let bad_trans = r#"{"id":"ORD-3","spec":"0.5","check":{"method":"order","matrix":[[1,1,0],[0,1,1],[0,0,1]]}}"#;
    let o3 = judge_claim_text(bad_trans);
    assert_eq!(o3.verdict, "reject");
    assert_eq!(o3.tag.as_deref(), Some("CertificateInvalid[trans]"));

    // Exponential automorphism request beyond work cap (n = 10 > 9) -> skip.
    let mut rows = Vec::new();
    for i in 0..10 {
        let mut r = [0; 10];
        r[i] = 1;
        rows.push(format!("[{}]", r.iter().map(ToString::to_string).collect::<Vec<_>>().join(",")));
    }
    let big_aut = format!(
        "{{\"id\":\"ORD-4\",\"spec\":\"0.5\",\"check\":{{\"method\":\"order\",\"matrix\":[{}],\"expect\":{{\"automorphisms\":3628800}}}}}}",
        rows.join(",")
    );
    let o4 = judge_claim_text(&big_aut);
    assert_eq!(o4.verdict, "skip");
    assert_eq!(o4.exit_code(), 3);
}

#[test]
fn chromo_quadrances_spreads_hyperbolic_and_null_guards() {
    // 3-4-5 blue quadrance Q_b((0,0), (3,4)) = 25, red Q_r = -7, green Q_g = 24 (25^2 = (-7)^2 + 24^2).
    let qb = judge_claim_text(
        r#"{"id":"CH-1","spec":"0.5","check":{"method":"chromo","op":"Q_b","a":[0,0],"b":[3,4],"expect":25}}"#,
    );
    assert_eq!(qb.verdict, "pass");
    let qr = judge_claim_text(
        r#"{"id":"CH-2","spec":"0.5","check":{"method":"chromo","op":"Q_r","a":[0,0],"b":[3,4],"expect":-7}}"#,
    );
    assert_eq!(qr.verdict, "pass");
    let qg = judge_claim_text(
        r#"{"id":"CH-3","spec":"0.5","check":{"method":"chromo","op":"Q_g","a":[0,0],"b":[3,4],"expect":24}}"#,
    );
    assert_eq!(qg.verdict, "pass");

    // Blue spread s_b((1,0), (3,4)) = 16/25.
    let sb = judge_claim_text(
        r#"{"id":"CH-4","spec":"0.5","check":{"method":"chromo","op":"s_b","a":[1,0],"b":[3,4],"expect":"16/25"}}"#,
    );
    assert_eq!(sb.verdict, "pass");

    // Red null line (1,1): Q_r = 1 - 1 = 0 -> NullLine.
    let null_r = judge_claim_text(
        r#"{"id":"CH-5","spec":"0.5","check":{"method":"chromo","op":"s_r","a":[1,1],"b":[2,0]}}"#,
    );
    assert_eq!(null_r.verdict, "reject");
    assert_eq!(null_r.tag.as_deref(), Some("NullLine"));

    // Hyperbolic null point (1,0,1) -> NullPoint.
    let null_h = judge_claim_text(
        r#"{"id":"CH-6","spec":"0.5","check":{"method":"chromo","op":"q_h","a":[1,0,1],"b":[0,0,1]}}"#,
    );
    assert_eq!(null_h.verdict, "reject");
    assert_eq!(null_h.tag.as_deref(), Some("NullPoint"));

    // Dimension mismatch -> WidthMismatch.
    let bad_dim = judge_claim_text(
        r#"{"id":"CH-7","spec":"0.5","check":{"method":"chromo","op":"Q_b","a":[1,2,3],"b":[4,5,6]}}"#,
    );
    assert_eq!(bad_dim.verdict, "reject");
    assert_eq!(bad_dim.tag.as_deref(), Some("WidthMismatch"));
}

#[test]
fn cli_end_to_end_for_estimate_order_and_chromo() {
    let (code, line) = run_cli(
        r#"{"id":"CLI-EST","spec":"0.5","check":{"method":"estimate","op":"lt","lhs":{"value":"1/2","n":10,"interval":[0,1]},"rhs":{"exact":"1/2"}}}"#,
    );
    assert_eq!(code, 0);
    let parsed = parse_json_strict(&line).unwrap();
    assert_eq!(parsed.get("verdict").and_then(|v| v.as_str()), Some("undetermined"));

    let (code2, line2) = run_cli(
        r#"{"id":"CLI-CH","spec":"0.5","check":{"method":"chromo","op":"s_b","a":[1,0],"b":[3,4],"expect":"16/25"}}"#,
    );
    assert_eq!(code2, 0);
    let parsed2 = parse_json_strict(&line2).unwrap();
    assert_eq!(parsed2.get("verdict").and_then(|v| v.as_str()), Some("pass"));
}

#[test]
fn review_v051_discrete_probes_v07_v13_v14_v16_n01() {
    // V07: empty order matrix rejected as format_error (aligns with schema minItems: 1).
    assert_eq!(
        judge_claim_text(r#"{"id":"V07","spec":"0.5","check":{"method":"order","matrix":[]}}"#).verdict,
        "format_error"
    );

    // V13: malformed later expect field behind earlier mismatch returns format_error, not reject.
    assert_eq!(
        judge_claim_text(
            r#"{"id":"V13","spec":"0.5","check":{"method":"order","matrix":[[1]],"expect":{"height":9,"width":"bad"}}}"#
        )
        .verdict,
        "format_error"
    );

    // V14: malformed expect field behind invalid relation returns format_error, not CertificateInvalid.
    assert_eq!(
        judge_claim_text(
            r#"{"id":"V14","spec":"0.5","check":{"method":"order","matrix":[[0]],"expect":{"height":"bad"}}}"#
        )
        .verdict,
        "format_error"
    );

    // V16: negative denominator rejected as format_error.
    assert_eq!(
        judge_claim_text(
            r#"{"id":"V16","spec":"0.5","check":{"method":"estimate","op":"le","lhs":{"exact":"1/-2"},"rhs":{"exact":0}}}"#
        )
        .verdict,
        "format_error"
    );

    // N01 / N02: exact point span comparison 0 < 10^90 succeeds without overflow.
    let big = format!("1{}", "0".repeat(90));
    let n01 = format!(
        r#"{{"id":"N01","spec":"0.5","check":{{"method":"estimate","op":"lt","lhs":{{"exact":0}},"rhs":{{"exact":"{big}"}}}}}}"#
    );
    assert_eq!(judge_claim_text(&n01).verdict, "pass");
}
