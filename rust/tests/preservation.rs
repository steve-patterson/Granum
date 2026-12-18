//! Preservation contract tests (`spec: "0.5"`), property tests, cross-release
//! diagnosis, Rule 150 ring example, schema validation, and CLI tests.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing, clippy::panic)]

use std::collections::BTreeSet;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

use granum_kernel::checker::json::{parse_json_strict, J};
use granum_kernel::checker::{judge_claim_text, judge_with_report, KERNEL_VERSION};
use granum_kernel::library::mpoly::Poly;
use granum_kernel::library::preservation::{self, CountPred, Decision};
use granum_kernel::{
    CoarsenCert, CoarsenMode, CongruenceCert, ErrorCode, FiniteMachine, Grain, KResult,
    NondetQuotient, Order, Perm, Projection, Rat, Rel, Set, Z,
};

fn j_subset_eq(want: &J, got: &J, path: &str) {
    match (want, got) {
        (J::Obj(w_kv), J::Obj(_)) => {
            for (k, wv) in w_kv {
                let Some(gv) = got.get(k) else {
                    panic!("{path}.{k} missing in reply: {got:?}");
                };
                j_subset_eq(wv, gv, &format!("{path}.{k}"));
            }
        }
        (J::Arr(wa), J::Arr(ga)) => {
            assert_eq!(wa.len(), ga.len(), "{path}: array len {} != {}", ga.len(), wa.len());
            for (i, (wv, gv)) in wa.iter().zip(ga).enumerate() {
                j_subset_eq(wv, gv, &format!("{path}[{i}]"));
            }
        }
        _ => assert_eq!(got, want, "{path}: mismatch"),
    }
}

fn check_contract_file(rel: &str, expected_count: usize) {
    let path = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/..")).join(rel);
    let raw = std::fs::read_to_string(&path).unwrap();
    let lines: Vec<&str> = raw.lines().filter(|l| !l.trim().is_empty()).collect();
    assert_eq!(lines.len(), expected_count, "{rel}: wrong vector count");

    for line in lines {
        let row = parse_json_strict(line).unwrap();
        let req_j = row.get("request").unwrap();
        let expect_j = row.get("expect").unwrap();
        let id = req_j.get("id").unwrap().as_str().unwrap();

        // Re-serialize request verbatim from the line by extracting `"request":...,"expect":`
        // or simply build canonical JSON from the parsed request:
        let req_text = serialize_j(req_j);
        let out = judge_claim_text(&req_text);
        let reply_line = out.line();
        assert!(!reply_line.contains('\n'), "{id}: reply must be single line");
        let reply = parse_json_strict(&reply_line).unwrap();
        j_subset_eq(expect_j, &reply, id);

        let want_verdict = expect_j.get("verdict").unwrap().as_str().unwrap();
        let want_exit = match want_verdict {
            "pass" | "reject" => 0,
            "format_error" => 2,
            "skip" => 3,
            _ => 4,
        };
        assert_eq!(out.exit_code(), want_exit, "{id}: wrong exit code");
    }
}

fn serialize_j(j: &J) -> String {
    match j {
        J::Null => "null".to_string(),
        J::Bool(b) => b.to_string(),
        J::Num(s) => s.clone(),
        J::Str(s) => granum_kernel::checker::json::json_string(s),
        J::Arr(a) => format!("[{}]", a.iter().map(serialize_j).collect::<Vec<_>>().join(",")),
        J::Obj(kv) => format!(
            "{{{}}}",
            kv.iter()
                .map(|(k, v)| format!("{}:{}", granum_kernel::checker::json::json_string(k), serialize_j(v)))
                .collect::<Vec<_>>()
                .join(",")
        ),
    }
}

#[test]
fn contract_all_42_vectors_match() {
    check_contract_file("tests/contract/vectors.jsonl", 42);
}

#[test]
fn cross_release_rescale_vs_determines_diagnosis() {
    // Domain 1: [-1, 1, 2, 3], divisor 2, question "x > 0?".
    // rescale fails at sample index 1 (x = 1 -> q = 0 -> reconstructed 0),
    // yet determines proves the original truth values [0, 1, 1, 1] ARE recoverable
    // from quotients [-1, 0, 1, 1] (dense labels [0, 1, 2, 2]).
    let px = Grain::unit("px").unwrap();
    let d1 = preservation::rescale(&px, 2, 8, &[-1, 1, 2, 3], CountPred::Gt(0)).unwrap();
    assert!(!d1.holds());
    let id4 = FiniteMachine::new(4, 1, vec![vec![0], vec![1], vec![2], vec![3]]).unwrap();
    let p1 = Projection::new(3, vec![0, 1, 2, 2]).unwrap();
    let det1 = preservation::determines(&id4, &p1, &[], &[0, 1, 1, 1]).unwrap();
    assert!(det1.holds(), "domain [-1,1,2,3] retains enough information to answer x > 0");

    // Domain 2: [-1, 0, 1, 2, 3], divisor 2 -> quotients [-1, 0, 0, 1, 1] (labels [0, 1, 1, 2, 2]).
    // Both rescale AND determines fail: 0 and 1 collide on quotient 0 with answers 0 vs 1.
    let d2 = preservation::rescale(&px, 2, 8, &[-1, 0, 1, 2, 3], CountPred::Gt(0)).unwrap();
    assert!(!d2.holds());
    let id5 = FiniteMachine::new(5, 1, vec![vec![0], vec![1], vec![2], vec![3], vec![4]]).unwrap();
    let p2 = Projection::new(3, vec![0, 1, 1, 2, 2]).unwrap();
    let det2 = preservation::determines(&id5, &p2, &[], &[0, 0, 1, 1, 1]).unwrap();
    match det2 {
        Decision::Refuted { witness, .. } => {
            assert_eq!(witness.states, [1, 2]);
            assert_eq!(witness.answers, [0, 1]);
        }
        Decision::Preserved(_) => panic!("domain [-1,0,1,2,3] must refute determines"),
    }
}

#[test]
fn property_refinement_repairs_determines_and_stabilizes() {
    // Compass with [0, 1, 2, 1]: refutes at 1 tick, and reapplying its refinement makes it pass
    // with no further split.
    let mc = FiniteMachine::new(4, 1, vec![vec![1], vec![2], vec![3], vec![0]]).unwrap();
    let pi = Projection::new(3, vec![0, 1, 2, 1]).unwrap();
    let obs = [0, 1, 2, 1];
    let Decision::Refuted { evidence, .. } = preservation::determines(&mc, &pi, &[0], &obs).unwrap() else {
        panic!("expected refutation");
    };
    let k2 = evidence.refinement.iter().copied().max().unwrap() + 1;
    let refined = Projection::new(k2, evidence.refinement.clone()).unwrap();
    let Decision::Preserved(ev2) = preservation::determines(&mc, &refined, &[0], &obs).unwrap() else {
        panic!("reapplying refinement must preserve");
    };
    assert_eq!(ev2.refinement, evidence.refinement, "second refinement must not split further");
}

#[test]
fn property_state_renumbering_invariance() {
    // Renumbering states by permutation σ preserves verdict of determines, endpoints, commutes, direct_support.
    let sigma = [2usize, 0, 3, 1];
    let inv = [1usize, 3, 0, 2]; // inv[sigma[x]] == x
    let orig_step = vec![vec![1], vec![2], vec![3], vec![0]];
    let mut ren_step = vec![vec![0]; 4];
    for x in 0..4 {
        ren_step[sigma[x]][0] = sigma[orig_step[x][0]];
    }
    let orig_map = [0usize, 1, 2, 1];
    let mut ren_map = [0usize; 4];
    for x in 0..4 {
        ren_map[sigma[x]] = orig_map[x];
    }
    let orig_obs = [10i64, 20, 30, 20];
    let mut ren_obs = [0i64; 4];
    for x in 0..4 {
        ren_obs[sigma[x]] = orig_obs[x];
    }
    let mc1 = FiniteMachine::new(4, 1, orig_step).unwrap();
    let mc2 = FiniteMachine::new(4, 1, ren_step).unwrap();
    let p1 = Projection::new(3, orig_map.to_vec()).unwrap();
    let p2 = Projection::new(3, ren_map.to_vec()).unwrap();

    for horizon in [vec![], vec![0], vec![0, 0]] {
        assert_eq!(
            preservation::determines(&mc1, &p1, &horizon, &orig_obs).unwrap().holds(),
            preservation::determines(&mc2, &p2, &horizon, &ren_obs).unwrap().holds()
        );
        assert_eq!(
            preservation::endpoints(&mc1, &p1, &horizon).unwrap().holds(),
            preservation::endpoints(&mc2, &p2, &horizon).unwrap().holds()
        );
    }

    // Commutes invariance under conjugation σ ∘ g ∘ σ⁻¹.
    for g in [[0, 3, 2, 1], [2, 3, 0, 1]] {
        let mut g_conj = [0usize; 4];
        for y in 0..4 {
            g_conj[y] = sigma[g[inv[y]]];
        }
        assert_eq!(
            preservation::commutes(&mc1, &Perm::new(g.to_vec()).unwrap()).unwrap().holds(),
            preservation::commutes(&mc2, &Perm::new(g_conj.to_vec()).unwrap()).unwrap().holds()
        );
    }
}

#[test]
fn exhaustive_3state_differential_check_for_endpoints() {
    // Check all 27 3-state 1-input machines × surjective 2-class partitions × horizon 2
    // against brute-force abstract path enumeration.
    let maps = [vec![0, 0, 1], vec![0, 1, 0], vec![1, 0, 0]];
    for s0 in 0..3 {
        for s1 in 0..3 {
            for s2 in 0..3 {
                let step = [s0, s1, s2];
                let mc = FiniteMachine::new(3, 1, vec![vec![s0], vec![s1], vec![s2]]).unwrap();
                for map in &maps {
                    let pi = Projection::new(2, map.clone()).unwrap();
                    let dec = preservation::endpoints(&mc, &pi, &[0, 0]).unwrap();
                    // Independent brute-force check of exact vs projected endpoints at horizon 2.
                    let mut exact = [BTreeSet::new(), BTreeSet::new()];
                    let mut edges = BTreeSet::new();
                    for x in 0..3 {
                        edges.insert((map[x], map[step[x]]));
                        exact[map[x]].insert(map[step[step[x]]]);
                    }
                    let mut proj = [BTreeSet::new(), BTreeSet::new()];
                    for (a, slot) in proj.iter_mut().enumerate() {
                        for b in 0..2 {
                            for c in 0..2 {
                                if edges.contains(&(a, b)) && edges.contains(&(b, c)) {
                                    slot.insert(c);
                                }
                            }
                        }
                    }
                    let want_holds = exact == proj;
                    assert_eq!(dec.holds(), want_holds, "step={step:?} map={map:?}");
                    if let Decision::Refuted { witness, .. } = dec {
                        assert_eq!(witness.labels.len(), 3);
                        assert_eq!(witness.survivors.len(), 3);
                        assert!(witness.survivors[2].is_empty());
                    }
                }
            }
        }
    }
}

#[test]
fn kit_existing_api_tests_pass() -> KResult<()> {
    // 1. Compass has two different questions.
    let cycle = FiniteMachine::new(4, 1, vec![vec![1], vec![2], vec![3], vec![0]])?;
    let p = Projection::new(3, vec![0, 1, 2, 1])?;
    let err = CongruenceCert::verify(&cycle, &p).unwrap_err();
    assert_eq!(err.counterexample.as_deref(), Some(&[1, 3, 0][..]));
    let coarse = NondetQuotient::from_projection(&cycle, &p)?;
    let mut east = Set::empty(3);
    east.insert(0)?;
    let vertical = coarse.step_set(&east, 0)?;
    assert_eq!(vertical.iter().collect::<Vec<_>>(), vec![1]);
    let later = coarse.step_set(&vertical, 0)?;
    assert_eq!(later.iter().collect::<Vec<_>>(), vec![0, 2]);

    // 2. Closure adds an unwitnessed comparison.
    let mut r = Rel::identity(4);
    r.insert(0, 1)?;
    r.insert(2, 3)?;
    let o = Order::order(r)?;
    let p2 = Projection::new(3, vec![0, 1, 1, 2])?;
    let w = CoarsenCert::verify(&o, &p2, CoarsenMode::WeakAcyclic)?;
    assert!(w.coarse_order().le(0, 2)?);
    assert!(!o.le(0, 3)?);
    assert!(CoarsenCert::verify(&o, &p2, CoarsenMode::StrongCongruent).is_err());

    // 3. One cell survives as an exact polynomial.
    let h = Poly::<Rat>::var(&(), 0)?;
    let linear = h.scale(&Rat::from_int(2000))?;
    let corner = h.mul(&h)?;
    let poly = linear.add(&corner)?;
    let k = poly.truncate_weighted(&[(0, 1)], 2);
    let rem = poly.sub(&k)?;
    assert!(linear.eq_poly(&k)?);
    assert!(corner.eq_poly(&rem)?);
    assert!(poly.eq_poly(&k.add(&rem)?)?);

    // 4. Remainder and narrowing are separate.
    let x = Z::new(-7, 8, Grain::unit("px")?)?;
    let (q, r) = x.divmod(2)?;
    assert_eq!((q.value(), r.value()), (-4, 1));
    assert_eq!(q.narrow(4)?.regrain(2)?.add(&r)?.value(), -7);
    let (too_large, _) = Z::new(16, 8, Grain::unit("px")?)?.divmod(2)?;
    assert_eq!(too_large.narrow(4).unwrap_err().code, ErrorCode::Overflow);
    Ok(())
}

#[test]
fn schema_parses_strictly_and_edge_guards_work() {
    let root = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/.."));
    let schema_raw = std::fs::read_to_string(root.join("schemas/granum.schema.json")).unwrap();
    let schema = parse_json_strict(&schema_raw).unwrap();
    assert!(schema.get("$schema").is_some());

    // Unsupported spec version (including retired "0.4") -> skip (exit 3, report: null).
    for old_spec in ["9.9", "0.4"] {
        let req = format!(r#"{{"id":"S99","spec":"{old_spec}","check":{{"method":"determines"}}}}"#);
        let (o, rep) = judge_with_report(&req);
        assert_eq!(o.verdict, "skip");
        assert_eq!(o.exit_code(), 3);
        assert!(rep.is_none());
    }

    // Work limit exceeded (horizon > 4096) -> skip (exit 3).
    let big_inputs = vec!["0"; 5000].join(",");
    let huge = format!(
        r#"{{"id":"W01","spec":"0.5","check":{{"method":"endpoints","step":[[0]],"map":[0],"inputs":[{big_inputs}]}}}}"#
    );
    let o3 = judge_claim_text(&huge);
    assert_eq!(o3.verdict, "skip");
    assert_eq!(o3.exit_code(), 3);

    // Float literal, duplicate key, and empty id -> format_error (exit 2).
    assert_eq!(
        judge_claim_text(r#"{"id":"F1","spec":"0.5","check":{"method":"truncate","grain":"px","coeff":[1.5],"below":1,"samples":[1],"test":{"op":"even"}}}"#).verdict,
        "format_error"
    );
    assert_eq!(
        judge_claim_text(r#"{"id":"D1","id":"D2","spec":"0.5","check":{"method":"endpoints","step":[[0]],"map":[0],"inputs":[]}}"#).verdict,
        "format_error"
    );
    assert_eq!(
        judge_claim_text(r#"{"id":"","spec":"0.5","check":{"method":"endpoints","step":[[0]],"map":[0],"inputs":[]}}"#).verdict,
        "format_error"
    );

    // Rescale overflow on a LATER sample still blocks the report (no partial pass/reject report).
    let late_ov = r#"{"id":"Q99","spec":"0.5","check":{"method":"rescale","grain":"px","divisor":2,"bits":4,"samples":[1,16],"test":{"op":"gt","value":0}}}"#;
    let (o4, r4) = judge_with_report(late_ov);
    assert_eq!(o4.verdict, "reject");
    assert_eq!(o4.tag.as_deref(), Some("Overflow"));
    assert!(r4.is_none());
    assert!(o4.report_json.is_none());
}

#[test]
fn granum_check_cli_end_to_end() {
    let bin = env!("CARGO_BIN_EXE_granum_check");
    let run_cli = |args: &[&str], stdin_data: &str| -> (i32, String) {
        let mut child = Command::new(bin)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.as_mut().unwrap().write_all(stdin_data.as_bytes()).unwrap();
        let out = child.wait_with_output().unwrap();
        (out.status.code().unwrap_or(-1), String::from_utf8(out.stdout).unwrap())
    };

    // Valid D01 request via stdin -> exit 0, verdict reject, typed witness in report.
    let d01 = r#"{"id":"D01","spec":"0.5","check":{"method":"determines","step":[[1],[2],[3],[0]],"map":[0,1,2,1],"inputs":[0],"observe":[0,1,2,1]}}"#;
    let (code, stdout) = run_cli(&[], d01);
    assert_eq!(code, 0);
    let parsed = parse_json_strict(stdout.trim()).unwrap();
    assert_eq!(parsed.get("verdict").unwrap().as_str(), Some("reject"));
    assert_eq!(parsed.get("kernel").unwrap().as_str(), Some(KERNEL_VERSION));
    assert_eq!(
        parsed.get("report").unwrap().get("witness").unwrap().get("kind").unwrap().as_str(),
        Some("pair")
    );

    // Unknown CLI flag -> exit 2, format_error.
    let (code2, stdout2) = run_cli(&["--bogus"], "");
    assert_eq!(code2, 2);
    assert_eq!(parse_json_strict(stdout2.trim()).unwrap().get("verdict").unwrap().as_str(), Some("format_error"));
}

#[test]
fn rescale_output_grain_chaining_predicates_and_symmetric_z_bounds() {
    // Stage 1: px/2 with divisor 2 -> output_grain "px" (round-trips through Grain::parse).
    let s1 = judge_claim_text(
        r#"{"id":"RC-1","spec":"0.5","check":{"method":"rescale","grain":"px/2","divisor":2,"bits":8,"samples":[-10,0,10],"test":{"op":"ge","value":0}}}"#,
    );
    assert_eq!(s1.verdict, "pass");
    let rep1 = parse_json_strict(s1.report_json.as_deref().unwrap()).unwrap();
    let out_g1 = rep1.get("output_grain").and_then(|v| v.as_str()).unwrap();
    assert_eq!(out_g1, "px");

    // Stage 2: feed stage 1's output_grain directly into a second rescale stage -> "4*px".
    let s2_req = format!(
        r#"{{"id":"RC-2","spec":"0.5","check":{{"method":"rescale","grain":"{out_g1}","divisor":4,"bits":8,"samples":[-5,0,5],"test":{{"op":"lt","value":0}}}}}}"#
    );
    let s2 = judge_claim_text(&s2_req);
    assert_eq!(s2.verdict, "pass");
    let rep2 = parse_json_strict(s2.report_json.as_deref().unwrap()).unwrap();
    assert_eq!(rep2.get("output_grain").and_then(|v| v.as_str()), Some("4*px"));

    // Dimensionless grain "1" with divisor 2 -> output_grain "2", plus le/eq predicates.
    let s3 = judge_claim_text(
        r#"{"id":"RC-3","spec":"0.5","check":{"method":"rescale","grain":"1","divisor":2,"bits":8,"samples":[0,2,4],"test":{"op":"le","value":2}}}"#,
    );
    assert_eq!(s3.verdict, "pass");
    let rep3 = parse_json_strict(s3.report_json.as_deref().unwrap()).unwrap();
    assert_eq!(rep3.get("output_grain").and_then(|v| v.as_str()), Some("2"));

    let s4 = judge_claim_text(
        r#"{"id":"RC-4","spec":"0.5","check":{"method":"truncate","grain":"px/2","coeff":[0,2,1],"below":2,"samples":[0,1],"test":{"op":"eq","value":0}}}"#,
    );
    assert_eq!(s4.verdict, "pass");

    // Symmetric Z[8] bounds: |q| <= 127 (so -127 passes, -128 overflows).
    let ok127 = judge_claim_text(
        r#"{"id":"RC-5","spec":"0.5","check":{"method":"rescale","grain":"px","divisor":1,"bits":8,"samples":[-127,127],"test":{"op":"ge","value":0}}}"#,
    );
    assert_eq!(ok127.verdict, "pass");
    let ov128 = judge_claim_text(
        r#"{"id":"RC-6","spec":"0.5","check":{"method":"rescale","grain":"px","divisor":1,"bits":8,"samples":[-128],"test":{"op":"ge","value":0}}}"#,
    );
    assert_eq!(ov128.verdict, "reject");
    assert_eq!(ov128.tag.as_deref(), Some("Overflow"));
}

#[test]
fn review_v051_witness_ordering_budgets_and_rule150_examples() {
    // W01: endpoints selects the lexicographically smallest entire path [0, 0, 0, 2]
    // over any impossible endpoint (not endpoint-first [0, 0, 2, 1]).
    let w01 = judge_claim_text(
        r#"{"id":"W01","spec":"0.5","check":{"method":"endpoints","step":[[0],[0],[1],[2]],"map":[0,1,2,0],"inputs":[0,0,0]}}"#,
    );
    assert_eq!(w01.verdict, "reject");
    let w01_rep = parse_json_strict(w01.report_json.as_deref().unwrap()).unwrap();
    let w01_labels: Vec<i64> = w01_rep
        .get("witness")
        .unwrap()
        .get("labels")
        .unwrap()
        .as_arr()
        .unwrap()
        .iter()
        .map(|v| v.as_i64().unwrap())
        .collect();
    assert_eq!(w01_labels, vec![0, 0, 0, 2]);

    // W02: direct_support selects shortest 2-hop witness [0, 2, 3] (not 3-hop [0, 2, 3, 1]).
    let mut r = Rel::identity(6);
    r.insert(0, 1).unwrap();
    r.insert(2, 3).unwrap();
    r.insert(4, 5).unwrap();
    let ord = Order::order(r).unwrap();
    let pi = Projection::new(4, vec![0, 2, 2, 3, 3, 1]).unwrap();
    match preservation::direct_support(&ord, &pi).unwrap() {
        Decision::Refuted { witness, .. } => {
            assert_eq!(witness.labels, vec![0, 2, 3]);
            assert_eq!(witness.fine_edges, vec![[0, 1], [2, 3]]);
        }
        Decision::Preserved(_) => panic!("expected Refuted for W02"),
    }

    // B06: determines with n = k = h = 128, m = 1 does NOT incur k^2 * h quotient penalty.
    let n = 128usize;
    let step: Vec<Vec<usize>> = (0..n).map(|i| vec![i]).collect();
    let map: Vec<usize> = (0..n).collect();
    let inputs = vec![0usize; 128];
    let obs = vec![0i64; n];
    let mc = FiniteMachine::new(n, 1, step).unwrap();
    let proj = Projection::new(n, map).unwrap();
    assert!(preservation::determines(&mc, &proj, &inputs, &obs).unwrap().holds());

    // R07: public Rust preservation::rescale enforces MAX_SAMPLES directly (4097 -> Err(Overflow)).
    let too_many = vec![0i64; preservation::limits::MAX_SAMPLES + 1];
    assert_eq!(
        preservation::rescale(&Grain::unit("px").unwrap(), 2, 4, &too_many, CountPred::Even)
            .unwrap_err()
            .code,
        ErrorCode::Overflow
    );

    // Reproducible Rule 150 eight-cell ring examples: determines passes, endpoints refutes
    // with canonical spurious history [1, 3, 3, 3, 3] whose survivors drop to [] at tick 3.
    let root = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/.."));
    let det_raw = std::fs::read_to_string(root.join("examples/rule150_determines.json")).unwrap();
    let det_out = judge_claim_text(&det_raw);
    assert_eq!(det_out.verdict, "pass");

    let end_raw = std::fs::read_to_string(root.join("examples/rule150_endpoints.json")).unwrap();
    let end_out = judge_claim_text(&end_raw);
    assert_eq!(end_out.verdict, "reject");
    let end_rep = parse_json_strict(end_out.report_json.as_deref().unwrap()).unwrap();
    let r150_labels: Vec<i64> = end_rep
        .get("witness")
        .unwrap()
        .get("labels")
        .unwrap()
        .as_arr()
        .unwrap()
        .iter()
        .map(|v| v.as_i64().unwrap())
        .collect();
    assert_eq!(r150_labels, vec![1, 3, 3, 3, 3]);
    let r150_surv_lens: Vec<usize> = end_rep
        .get("witness")
        .unwrap()
        .get("survivors")
        .unwrap()
        .as_arr()
        .unwrap()
        .iter()
        .map(|v| v.as_arr().unwrap().len())
        .collect();
    assert_eq!(r150_surv_lens, vec![8, 8, 8, 0, 0]);
}
