//! Granum v0.3.1 hardening regression tests: P0 soundness fixes, P1 sealing & v0.3
//! checker alignment, P2 parser/DoS/panic elimination, and P3 CLI + v0.2 verification.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing, clippy::panic)]

use std::io::Write;
use std::process::{Command, Stdio};

use granum_kernel::checker::common::{parse_expr, parse_json_strict, with_spec, SpecMode};
use granum_kernel::checker::judge_claim_text;
use granum_kernel::kernel::fp::{is_prime, Field};
use granum_kernel::kernel::measure::Pt;
use granum_kernel::kernel::process::{bounded_live, Emit, Process};
use granum_kernel::kernel::projection::{Plurality, Projection};
use granum_kernel::kernel::relation::Rel;
use granum_kernel::library::abstraction::{FiniteMachine, NondetQuotient};
use granum_kernel::library::chromo;
use granum_kernel::library::estreg;
use granum_kernel::library::growth::{self, Dynamics, Grow, GrowInput, GrowInvariants, GrowState};
use granum_kernel::library::field::ExactField;
use granum_kernel::library::mpoly::{self, NzDomain, Poly, RatFn, Sos, SosCert};
use granum_kernel::library::orders;
use granum_kernel::library::symmetry::{presets, GrainMatrix, SiteSpec, Space, SymCert, TransportCert, TransportEdge};
use granum_kernel::{CertDetail, ErrorCode, Est, Form, Grain, Order, Rat, Set, SiteId, Z};

fn px() -> Grain {
    Grain::unit("px").unwrap()
}

// =============================================================================
// P0: Soundness & False-Positive Regressions
// =============================================================================

#[test]
fn p0_s01_sos_rejects_unvalidated_constraints_and_undeclared_poles() {
    // Library API: proving -1 >= 0 with an undeclared constraint g = -1 must fail.
    let neg1 = RatFn::from_int(&(), -1).unwrap();
    let one = RatFn::from_int(&(), 1).unwrap();
    let forged = SosCert {
        multiplier: one.clone(),
        multiplier_sos: None,
        squares: Sos { terms: vec![] },
        constraints: vec![(neg1.clone(), Sos { terms: vec![(Rat::ONE, one.clone())] })],
        uses_hypotheses: vec![],
    };
    assert_eq!(
        mpoly::sos_check(&neg1, &forged, &[], &[]).unwrap_err().code,
        ErrorCode::CertificateInvalid(CertDetail::Sos)
    );

    // JSON checker: -1 >= 0 via unassumed constraint is rejected with CertificateInvalid[sos].
    let exploit_json = r#"{
        "id": "SOS-EXPLOIT",
        "kind": "inequality",
        "check": {
            "method": "sos",
            "vars": ["x"],
            "claims_nonneg": ["-1"],
            "certificate": {
                "squares": [],
                "constraints": [{"g": "-1", "squares": [{"c": 1, "s": "1"}]}]
            }
        }
    }"#;
    let out = judge_claim_text(exploit_json, None);
    assert_eq!(out.verdict, "reject", "got {}", out.line());
    assert_eq!(out.tag.as_deref(), Some("CertificateInvalid[sos]"));

    // Legitimate constrained SOS with explicit assumptions_nonneg passes.
    let legit_json = r#"{
        "id": "SOS-LEGIT",
        "kind": "inequality",
        "check": {
            "method": "sos",
            "vars": ["s"],
            "assumptions_nonneg": ["s", "1 - s"],
            "claims_nonneg": ["4*s*(1-s)"],
            "certificate": {
                "constraints": [
                    {"g": "s", "squares": [{"c": 4, "s": "1 - s"}]},
                    {"g": "1 - s", "squares": [{"c": 4, "s": "s"}]}
                ]
            }
        }
    }"#;
    let out_ok = judge_claim_text(legit_json, None);
    assert_eq!(out_ok.verdict, "pass", "got {}", out_ok.line());

    // Library API: undeclared rational denominator in multiplier/target must fail.
    let x = RatFn::poly(Poly::<Rat>::var(&(), 0).unwrap()).unwrap();
    let a = RatFn::poly(Poly::<Rat>::var(&(), 1).unwrap()).unwrap();
    let xm1 = x.sub(&one).unwrap();
    let inv_xm1 = one.div(&granum_kernel::NonZero::new(xm1).unwrap()).unwrap();
    let inv_sq = inv_xm1.mul(&inv_xm1).unwrap();
    let pole_cert = SosCert {
        multiplier: inv_sq.clone(),
        multiplier_sos: Some(Sos { terms: vec![(Rat::ONE, inv_xm1.clone())] }),
        squares: Sos { terms: vec![(Rat::ONE, inv_xm1)] },
        constraints: vec![],
        uses_hypotheses: vec![a.clone()],
    };
    assert_eq!(
        mpoly::sos_check(&one, &pole_cert, &[a], &[]).unwrap_err().code,
        ErrorCode::CertificateInvalid(CertDetail::Sos)
    );
}

#[test]
fn p0_s02_routing_and_causal_fail_closed_guards() {
    // 1. Causal-routed compute enforces domain.width on Q (no silent overflow bypass).
    let q_ovf = r#"{
        "id": "ROUTE-OVF",
        "kind": "exact",
        "check": {
            "method": "compute",
            "domain": {"grain": "Q", "width": 4},
            "tags": {"T": "exact"},
            "let": [["r", "100 + 100"]],
            "expect": {"r": 200}
        }
    }"#;
    let out = judge_claim_text(q_ovf, None);
    assert_eq!(out.verdict, "reject", "got {}", out.line());
    assert_eq!(out.tag.as_deref(), Some("Overflow"));

    // 2. Causal-routed compute refuses algebra-only fields (nonzero / certificate / types).
    let bypass_compute = r#"{
        "id": "ROUTE-COMP",
        "kind": "exact",
        "check": {
            "method": "compute",
            "domain": {"grain": "Q", "width": 64},
            "tags": {"T": "exact"},
            "nonzero": ["0"],
            "let": [["r", "1 + 1"]],
            "expect": {"r": 2}
        }
    }"#;
    let out2 = judge_claim_text(bypass_compute, None);
    assert_eq!(out2.verdict, "skip", "got {}", out2.line());

    // 3. Causal-routed identity with forged certificate fails closed (skip), never pass.
    let bypass_ident = r#"{
        "id": "ROUTE-IDENT",
        "kind": "identity",
        "check": {
            "method": "identity",
            "inputs": {},
            "vars": ["x"],
            "nonzero": ["x"],
            "certificate": {"factorization": [{"of": "x", "c": 1, "factors": ["999"]}]},
            "claims": [["x", "x"]]
        }
    }"#;
    let out3 = judge_claim_text(bypass_ident, None);
    assert_eq!(out3.verdict, "skip", "got {}", out3.line());

    // 4. Causal-routed identity with non-array claims is format_error, never vacuous pass.
    let str_claims = r#"{
        "id": "ROUTE-STR-CLAIMS",
        "kind": "identity",
        "check": {
            "method": "identity",
            "inputs": {},
            "vars": ["x"],
            "claims": "0 = 1"
        }
    }"#;
    assert_eq!(judge_claim_text(str_claims, None).verdict, "format_error");

    // 5. Causal-routed `all` with non-array checks is format_error, never vacuous pass.
    let str_checks = r#"{
        "id": "ROUTE-STR-CHECKS",
        "kind": "exact",
        "check": {
            "method": "all",
            "checks": "rel_is_order(R)"
        }
    }"#;
    assert_eq!(judge_claim_text(str_checks, None).verdict, "format_error");
}

#[test]
fn p0_s03_s04_s05_live_zero_typed_compute_domain_and_transport_grain() {
    // S-03: bare-string live.zero is format_error (not vacuous pass).
    let bad_live = r#"{
        "id": "LIVE-STR",
        "kind": "process",
        "check": {
            "method": "process",
            "state": ["x"],
            "init": {"x": 0},
            "step": {"x": "x + 1"},
            "live": {
                "within": 2,
                "zero": "x - 9999",
                "starts": {"ranges": {"x": [0, 0]}}
            }
        }
    }"#;
    assert_eq!(judge_claim_text(bad_live, None).verdict, "format_error");

    // S-04a: string factorization.c in m_compute_typed is NOT defaulted to 1.
    let bad_fact_c = r#"{
        "id": "TYPED-FACT-C",
        "kind": "exact",
        "check": {
            "method": "compute",
            "inputs": {"a": 6},
            "types": {"inputs": {"a": {"carrier": "Z", "width": 8, "grain": "1"}}},
            "nonzero": ["a"],
            "certificate": {"factorization": [{"of": "a", "c": "5", "factors": ["2", "3"]}]},
            "let": [["r", "a"]],
            "expect": {"r": 6}
        }
    }"#;
    let out_fc = judge_claim_text(bad_fact_c, None);
    assert_eq!(out_fc.verdict, "reject", "got {}", out_fc.line());
    assert_eq!(out_fc.tag.as_deref(), Some("CertificateInvalid[witness]"));

    // S-04b: negative types.declare.width does NOT wrap to u32::MAX.
    let neg_w = r#"{
        "id": "TYPED-NEG-W",
        "kind": "exact",
        "check": {
            "method": "compute",
            "inputs": {"a": 3},
            "types": {
                "inputs": {"a": {"carrier": "Z", "width": 8, "grain": "1"}},
                "declare": {"r": {"width": -1}}
            },
            "let": [["r", "a + a"]],
            "expect": {"r": 6}
        }
    }"#;
    let out_nw = judge_claim_text(neg_w, None);
    assert_eq!(out_nw.verdict, "reject", "got {}", out_nw.line());
    assert_eq!(out_nw.tag.as_deref(), Some("WidthMismatch"));

    // S-04c: typed compute honors domain.width and rejects unknown domain.grain.
    let dom_ovf = r#"{
        "id": "TYPED-DOM",
        "kind": "exact",
        "check": {
            "method": "compute",
            "domain": {"grain": "Z", "width": 4},
            "inputs": {"a": 50},
            "types": {"inputs": {"a": {"carrier": "Z", "width": 8, "grain": "1"}}},
            "let": [["r", "a"]],
            "expect": {"r": 50}
        }
    }"#;
    assert_eq!(judge_claim_text(dom_ovf, None).tag.as_deref(), Some("Overflow"));

    let bogus_grain = r#"{
        "id": "BOGUS-GRAIN",
        "kind": "exact",
        "check": {
            "method": "compute",
            "domain": {"grain": "Bogus", "width": 8},
            "let": [["r", "1 + 1"]],
            "expect": {"r": 2}
        }
    }"#;
    assert_eq!(judge_claim_text(bogus_grain, None).verdict, "format_error");

    // Huge domain.width > i128::MAX must NOT become unbounded.
    let huge_w = r#"{
        "id": "HUGE-W",
        "kind": "exact",
        "check": {
            "method": "compute",
            "domain": {"grain": "Q", "width": 99999999999999999999999999999999999999999},
            "let": [["r", "1 + 1"]],
            "expect": {"r": 2}
        }
    }"#;
    let out_hw = judge_claim_text(huge_w, None);
    assert_eq!(out_hw.verdict, "reject", "got {}", out_hw.line());
    assert_eq!(out_hw.tag.as_deref(), Some("Overflow"));

    // S-05 / V03-1: regrain(2) + transport_quad must fail with GrainMismatch.
    let fb = presets::blue(px()).unwrap();
    let sp2 = Space::new(vec![
        SiteSpec::new(fb.clone(), None).unwrap(),
        SiteSpec::new(fb.clone(), None).unwrap(),
    ])
    .unwrap();
    let one = Some(Grain::one());
    let id_m = GrainMatrix::new(
        vec![px(), px()],
        vec![px(), px()],
        vec![
            vec![(Rat::ONE, one.clone()), (Rat::ZERO, None)],
            vec![(Rat::ZERO, None), (Rat::ONE, one)],
        ],
    )
    .unwrap();
    let tc = TransportCert::verify(&sp2, vec![TransportEdge { from: SiteId(0), to: SiteId(1), map: id_m }]).unwrap();
    let o0 = Pt::new(SiteId(0), vec![Z::new(0, 8, px()).unwrap(), Z::new(0, 8, px()).unwrap()]).unwrap();
    let p0 = Pt::new(SiteId(0), vec![Z::new(3, 8, px()).unwrap(), Z::new(4, 8, px()).unwrap()]).unwrap();
    let q0 = fb.quad(&o0, &p0).unwrap();
    let q0_regrained = q0.regrain(2).unwrap();
    assert_eq!(tc.transport_quad(&q0_regrained).unwrap_err().code, ErrorCode::GrainMismatch);

    // H-06: expression index 2^64 does NOT truncate to 0usize.
    assert!(parse_expr("[10, 20][18446744073709551616]").is_err());
}

// =============================================================================
// P1: Sealing, v0.3 Checker Alignment, Chromo, Order, Process, Abstraction
// =============================================================================

#[test]
fn p1_sealing_plurality_lossy_ledger_and_binary_tree_dot() {
    // Plurality rejects empty/whitespace and duplicate labels.
    assert_eq!(Plurality::new(vec!["".into()]).unwrap_err().code, ErrorCode::NotCanonical);
    assert_eq!(Plurality::new(vec!["  ".into()]).unwrap_err().code, ErrorCode::NotCanonical);
    assert_eq!(Plurality::new(vec!["a".into(), "a".into()]).unwrap_err().code, ErrorCode::NotCanonical);

    // Projection::apply_to(&Plurality) groups labels by macro-class and checks domain size.
    let pl = Plurality::new(vec!["a1".into(), "a2".into(), "b1".into()]).unwrap();
    let pi = Projection::new(2, vec![0, 0, 1]).unwrap();
    assert_eq!(pi.apply_to(&pl).unwrap(), vec![vec!["a1", "a2"], vec!["b1"]]);
    let wrong_pi = Projection::new(2, vec![0, 1]).unwrap();
    assert_eq!(wrong_pi.apply_to(&pl).unwrap_err().code, ErrorCode::WidthMismatch);

    // LossyLedger exposes only domain, codomain, counts, dropped (no projection()).
    let lossy = pi.classify_lossy(8, "instance labels").unwrap();
    assert_eq!((lossy.domain(), lossy.codomain(), lossy.dropped()), (3, 2, "instance labels"));
    assert_eq!(lossy.counts().counts(), &[2, 1]);

    // Pt::new and Form::dot_vec reject wrong-site coordinates.
    let fb = presets::blue(px()).unwrap();
    let o0 = Pt::new(SiteId(0), vec![Z::new(0, 8, px()).unwrap(), Z::new(0, 8, px()).unwrap()]).unwrap();
    let p0 = Pt::new(SiteId(0), vec![Z::new(3, 8, px()).unwrap(), Z::new(4, 8, px()).unwrap()]).unwrap();
    let q0 = fb.quad(&o0, &p0).unwrap();
    let sq0 = q0.mul(&q0).unwrap(); // Kind::None, site Some(SiteId(0)), grain px^4
    assert_eq!(Pt::new(SiteId(1), vec![sq0.clone()]).unwrap_err().code, ErrorCode::UndeclaredSymmetry);
    assert_eq!(Rat::frac(&sq0).unwrap_err().code, ErrorCode::UndeclaredSymmetry);

    // Binary-tree fold in Form::dot_vec avoids linear width blowup on 8D dense identity form.
    let n = 8;
    let axes = vec![px(); n];
    let px2 = px().mul(&px()).unwrap();
    let mut mat = vec![vec![Z::lit(0).unwrap(); n]; n];
    for (i, row) in mat.iter_mut().enumerate() {
        row[i] = Z::lit(1).unwrap();
    }
    let f8 = Form::new(None, axes, px2, mat).unwrap();
    let v8 = vec![Z::new(1, 8, px()).unwrap(); n];
    let q8 = f8.quad_vec(SiteId(0), &v8).unwrap();
    // 8 terms of width 16 -> binary tree depth 3 -> width 19 (linear fold would be 16 + 7 = 23).
    assert_eq!((q8.value(), q8.width()), (8, 19));
}

#[test]
fn p1_v03_checker_reject_contract_closed_expect_bits_and_preset_tag() {
    // 1. v0.3 reject CLI contract: verdict="reject", tag=inner, matches_expected=true, counterexample checked.
    let v03_rej = r#"{
        "id": "V03-REJ",
        "kind": "rejection",
        "check": {
            "method": "reject",
            "expect_error": "CertificateInvalid",
            "expect_detail": "congruence",
            "expect_counterexample": [0, 1, 0],
            "inner": {
                "method": "abstraction",
                "projection": {"codomain": 2, "map": [0, 0, 1, 1], "mode": "recoverable"},
                "target": {"kind": "congruence", "step": [[1], [2], [3], [0]]}
            }
        }
    }"#;
    let out = judge_claim_text(v03_rej, None);
    assert_eq!(out.verdict, "reject", "got {}", out.line());
    assert_eq!(out.tag.as_deref(), Some("CertificateInvalid[congruence]"));
    assert_eq!(out.matches_expected, Some(true));
    assert_eq!(out.expected.as_deref(), Some("CertificateInvalid[congruence]"));

    // Missing expect_detail on CertificateInvalid in v0.3 reject is format_error.
    let v03_no_det = v03_rej.replace(r#""expect_detail": "congruence","#, "");
    assert_eq!(judge_claim_text(&v03_no_det, None).verdict, "format_error");

    // 2. JSON float in v0.3 claim is format_error.
    let v03_float = r#"{"id":"F","extra":0.5,"check":{"method":"abstraction","target":{"kind":"vertex_transitive","adjacency":[[1],[0]],"generators":[[1,0]]}}}"#;
    assert_eq!(judge_claim_text(v03_float, None).verdict, "format_error");

    // 3. Non-bit matrix in v0.3 order and v0.2 order.expect.R is format_error.
    let v03_bad_bit = r#"{"method":"abstraction","target":{"kind":"alexandrov_profile","order":[[1,2],[0,1]],"event":0}}"#;
    assert_eq!(judge_claim_text(v03_bad_bit, None).verdict, "format_error");

    let v02_bad_expect_r = r#"{
        "id": "BAD-EXP-R",
        "kind": "exact",
        "check": {
            "method": "order",
            "R": [[1, 0], [0, 1]],
            "expect": {"R": [[1, 2], [0, 1]]}
        }
    }"#;
    assert_eq!(judge_claim_text(v02_bad_expect_r, None).verdict, "format_error");

    // 4. Unknown keys in v0.3 expect and non-object expect are format_error.
    let v03_typo_exp = r#"{"method":"abstraction","projection":{"codomain":2,"map":[0,1,0,1],"mode":"recoverable"},"target":{"kind":"congruence","step":[[1],[2],[3],[0]],"expect":{"quotient_steps":[[999]]}}}"#;
    assert_eq!(judge_claim_text(v03_typo_exp, None).verdict, "format_error");

    let v03_nonobj_exp = r#"{"method":"symmetry","space":{"axes":["px","px"],"form":{"preset":"blue","grain":"px"}},"site":0,"kind":"lattice","generators":[[["1@1",0],[0,"1@1"]]],"expect":42}"#;
    assert_eq!(judge_claim_text(v03_nonobj_exp, None).verdict, "format_error");

    // 5. Preset tag affects FormId, and space rejects sites != 1 on homogeneous shorthand.
    let f_a = presets::blue_tagged(px(), Some("a".into())).unwrap();
    let f_b = presets::blue_tagged(px(), Some("b".into())).unwrap();
    assert_ne!(f_a.id(), f_b.id());

    let bad_sites = r#"{"method":"symmetry","space":{"sites":99,"axes":["px","px"],"form":{"preset":"blue","grain":"px"}},"site":0,"kind":"lattice","generators":[[["1@1",0],[0,"1@1"]]]}"#;
    assert_eq!(judge_claim_text(bad_sites, None).verdict, "format_error");
}

#[test]
fn p1_chromo_order_process_symmetry_abstraction_and_estreg() {
    // H-02: chromo exact dimensions & symmetric matrices.
    let v3a = [Rat::ZERO, Rat::ZERO, Rat::ZERO];
    let v3b = [Rat::ZERO, Rat::ZERO, Rat::from_int(5)];
    assert_eq!(chromo::Q_b(&v3a, &v3b).unwrap_err().code, ErrorCode::WidthMismatch);
    assert_eq!(chromo::s_b(&[Rat::ONE, Rat::ZERO, Rat::from_int(10)], &[Rat::ONE, Rat::ZERO, Rat::from_int(-10)]).unwrap_err().code, ErrorCode::WidthMismatch);
    assert_eq!(chromo::dot(chromo::Form::Matrix(&[]), &[Rat::ONE, Rat::ONE], &[Rat::ONE, Rat::ONE]).unwrap_err().code, ErrorCode::WidthMismatch);
    let asym = vec![vec![Rat::ONE, Rat::from_int(2)], vec![Rat::ZERO, Rat::ONE]];
    assert_eq!(chromo::dot(chromo::Form::Matrix(&asym), &[Rat::ONE, Rat::ONE], &[Rat::ONE, Rat::ONE]).unwrap_err().code, ErrorCode::NotCanonical);

    // H-04: Order::lt(k, k) bounds check & StrictOrder::n().
    let po = Order::order(Rel::identity(2)).unwrap();
    assert_eq!(po.lt(99, 99).unwrap_err().code, ErrorCode::Overflow);
    assert_eq!(po.to_strict().n(), 2);

    // H-05: bounded_live does NOT falsely succeed on Emit::Widen and propagates Emit::Halt(code).
    let g = Grow { cap: 1, inv: GrowInvariants::default(), start: GrowState::from_pasts(vec![0]) };
    assert_eq!(
        bounded_live(&g, Some(2), &[GrowInput::Stem(vec![])], |s, _| s.k() == 1).unwrap_err().code,
        ErrorCode::LivenessFails
    );
    struct Halting;
    impl Process for Halting {
        type State = u8;
        type Input = ();
        type Out = ();
        type Wide = ();
        fn init(&self) -> u8 { 0 }
        fn step(&self, s: u8, _: &()) -> (u8, Emit<(), ()>) { (s, Emit::Halt(ErrorCode::Overflow)) }
    }
    assert_eq!(bounded_live(&Halting, Some(2), &[(), ()], |_, _| true).unwrap_err().code, ErrorCode::Overflow);

    // Non-square matrix in SymCert/TransportCert returns SymForm/SymTransport.
    let sp = Space::homogeneous(presets::blue(px()).unwrap(), None).unwrap();
    let rect = GrainMatrix::new(
        vec![px(), px()],
        vec![px()],
        vec![vec![(Rat::ONE, Some(Grain::one()))], vec![(Rat::ZERO, None)]],
    )
    .unwrap();
    assert_eq!(
        SymCert::verify(&sp, SiteId(0), true, vec![rect.clone()], None).unwrap_err().code,
        ErrorCode::CertificateInvalid(CertDetail::SymForm)
    );
    assert_eq!(
        TransportCert::verify(&sp, vec![TransportEdge { from: SiteId(0), to: SiteId(0), map: rect }]).unwrap_err().code,
        ErrorCode::CertificateInvalid(CertDetail::SymTransport)
    );

    // NondetQuotient::observable_interval checks active.universe().
    let m2 = FiniteMachine::new(2, 1, vec![vec![1], vec![0]]).unwrap();
    let pi = Projection::new(1, vec![0, 0]).unwrap();
    let nq = NondetQuotient::from_projection(&m2, &pi).unwrap();
    let mut wrong_u = Set::empty(3);
    wrong_u.insert(0).unwrap();
    assert_eq!(
        nq.observable_interval(&wrong_u, &[Rat::ONE, Rat::from_int(2)]).unwrap_err().code,
        ErrorCode::WidthMismatch
    );

    // orders: empty partition block rejected; max_antichains on empty poset returns [[]].
    let empty_po = Order::order(Rel::empty(0)).unwrap();
    assert_eq!(orders::max_antichains(&empty_po).unwrap(), vec![Vec::<usize>::new()]);
    assert_eq!(
        orders::chain_cover(&po, &[vec![0], vec![1], vec![]]).unwrap_err().code,
        ErrorCode::CertificateInvalid(CertDetail::ChainCover)
    );

    // GrowState self-loop rejected.
    assert_eq!(GrowState::from_pasts(vec![1]).order().unwrap_err().code, ErrorCode::NotCanonical);

    // estreg bound_for_n works cleanly.
    let b = estreg::lookup("bernoulli").unwrap().bound_for_n(&[Rat::ratio(1, 2).unwrap()], 10).unwrap();
    assert!(Est::new(Rat::ratio(1, 2).unwrap(), 10, b, "mm").is_ok());

    // Cross-field Poly<Fp> operations are rejected.
    let f5 = Field::new(5, 8).unwrap();
    let f7 = Field::new(7, 8).unwrap();
    match Poly::<granum_kernel::Fp>::var(&f5, 0).unwrap().add(&Poly::<granum_kernel::Fp>::var(&f7, 1).unwrap()) {
        Err(e) => assert_eq!(e.code, ErrorCode::WidthMismatch),
        Ok(_) => panic!("cross-field Poly::add must fail"),
    }

    // nz_derive on ZMod(6) rejects zero divisors (2, 2*x, 6) and accepts units (5).
    let p_two = Poly::constant(Rat::from_int(2));
    let p_five = Poly::constant(Rat::from_int(5));
    let p_x = Poly::var(&(), 0).unwrap();
    let p_2x = p_x.scale(&Rat::from_int(2)).unwrap();
    assert_eq!(mpoly::nz_derive(&p_two, NzDomain::ZMod(6), &[], &[]).unwrap_err().code, ErrorCode::DivisionByZero);
    assert_eq!(mpoly::nz_derive(&p_2x, NzDomain::ZMod(6), &[p_x], &[]).unwrap_err().code, ErrorCode::DivisionByZero);
    assert!(mpoly::nz_derive(&p_five, NzDomain::ZMod(6), &[], &[]).is_ok());
}

// =============================================================================
// P2: Strict RFC 8259 JSON, Scientific Float, Miller-Rabin, Caps & Panic Safety
// =============================================================================

#[test]
fn p2_strict_json_parser_and_dos_guards() {
    // Duplicate keys rejected.
    assert!(parse_json_strict(r#"{"a": 1, "a": 2}"#).is_err());
    // Invalid RFC 8259 numbers rejected.
    for bad in ["01", "-01", "1-2", "1+2", "--1", "1.2.3", "1e+", "1."] {
        assert!(parse_json_strict(bad).is_err(), "should reject {bad}");
    }
    // Invalid \u escapes / surrogates rejected; valid surrogate pair decoded accurately.
    assert!(parse_json_strict(r#""\u+041""#).is_err());
    assert!(parse_json_strict(r#""\uD800""#).is_err());
    assert!(parse_json_strict(r#""\uDC00""#).is_err());
    let emoji = parse_json_strict(r#""\uD83D\uDE00""#).unwrap();
    assert_eq!(emoji.str(), "\u{1F600}");

    // Deep JSON nesting rejected cleanly without stack overflow.
    let deep = format!("{}{}", "[".repeat(200), "]".repeat(200));
    assert!(parse_json_strict(&deep).is_err());
    assert_eq!(judge_claim_text(&deep, None).verdict, "format_error");

    // Deep expression nesting rejected cleanly.
    let deep_expr = format!("{}1{}", "(".repeat(200), ")".repeat(200));
    assert!(parse_expr(&deep_expr).is_err());

    // Scientific notation in expressions raises FloatLiteral.
    let sci = r#"{"id":"SCI","kind":"exact","check":{"method":"compute","domain":{"grain":"Q","width":32},"let":[["x","1e5"]],"expect":{"x":100000}}}"#;
    let out_sci = judge_claim_text(sci, None);
    assert_eq!(out_sci.verdict, "reject", "got {}", out_sci.line());
    assert_eq!(out_sci.tag.as_deref(), Some("FloatLiteral"));

    // 7-base deterministic Miller-Rabin handles 2^64 - 59 instantaneously.
    assert!(is_prime(u64::MAX - 58));
    assert!(Field::new(u64::MAX - 58, 64).is_ok());

    // growth::measure capped at n <= 8.
    assert_eq!(
        growth::measure(&Dynamics::Percolation(Rat::ratio(1, 2).unwrap()), 9).unwrap_err().code,
        ErrorCode::Overflow
    );

    // Schema-valid measure.expect_class omitting optional W does NOT panic.
    let optional_w = r#"{
        "id": "OPT-W",
        "kind": "process",
        "check": {
            "method": "process",
            "model": "sequential_growth",
            "growth": {"delta": 1, "cap": 4},
            "dynamics": {"kind": "percolation", "p": "1/2"},
            "measure": {
                "n": 2,
                "expect_class": {
                    "chain": {"causet": "order(refl_rel(2, [[0, 1]]))", "P": "1/2"}
                }
            }
        }
    }"#;
    let out_w = judge_claim_text(optional_w, None);
    assert_eq!(out_w.verdict, "pass", "got {}", out_w.line());
}

// =============================================================================
// P3: v0.2 SpecMode & End-to-End `granum_check` CLI Binary Tests
// =============================================================================

#[test]
fn p3_v02_spec_mode_and_granum_check_cli_end_to_end() {
    // Verify SpecMode::V02 path directly via with_spec.
    with_spec(SpecMode::V02, || {
        let out = judge_claim_text(
            r#"{"id":"V02-ORD","kind":"exact","check":{"method":"order","R":[[1,1],[0,1]],"expect":{"height":2,"tests":12}}}"#,
            None,
        );
        assert_eq!(out.verdict, "pass", "got {}", out.line());
    });

    let bin = env!("CARGO_BIN_EXE_granum_check");

    let run_stdin = |args: &[&str], input: &str| -> (i32, String) {
        let mut child = Command::new(bin)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn granum_check");
        child.stdin.as_mut().unwrap().write_all(input.as_bytes()).unwrap();
        let out = child.wait_with_output().unwrap();
        let code = out.status.code().unwrap_or(-1);
        let stdout = String::from_utf8(out.stdout).unwrap();
        (code, stdout)
    };

    // 1. Pass via stdin -> exit 0, valid single-line JSON, kernel="granum v0.3.1".
    let (code, stdout) = run_stdin(
        &[],
        r#"{"id":"CLI-PASS","kind":"exact","check":{"method":"compute","domain":{"grain":"Q","width":32},"let":[["x","2+2"]],"expect":{"x":4}}}"#,
    );
    assert_eq!(code, 0, "stdout: {stdout}");
    assert_eq!(stdout.lines().count(), 1);
    let parsed = parse_json_strict(stdout.trim()).expect("valid output json");
    assert_eq!(parsed.get("verdict").unwrap().str(), "pass");
    assert_eq!(parsed.get("kernel").unwrap().str(), granum_kernel::checker::KERNEL_VERSION);

    // 2. Malformed JSON -> exit 2, format_error.
    let (code, stdout) = run_stdin(&[], "{bad json");
    assert_eq!(code, 2);
    assert_eq!(parse_json_strict(stdout.trim()).unwrap().get("verdict").unwrap().str(), "format_error");

    // 3. Unknown CLI flag -> exit 2, format_error (not treated as filename).
    let (code, stdout) = run_stdin(&["--unknown-flag"], "");
    assert_eq!(code, 2);
    assert_eq!(parse_json_strict(stdout.trim()).unwrap().get("verdict").unwrap().str(), "format_error");

    // 4. Unsupported method -> exit 3, skip.
    let (code, stdout) = run_stdin(
        &["--suite", "wildberger"],
        r#"{"id":"CLI-SKIP","kind":"exact","check":{"method":"mset"}}"#,
    );
    assert_eq!(code, 3);
    assert_eq!(parse_json_strict(stdout.trim()).unwrap().get("verdict").unwrap().str(), "skip");

    // 5. File argument against real audit case AU-16 (pass) -> exit 0.
    let au16 = format!("{}/../tests/audit_cases/AU-16.json", env!("CARGO_MANIFEST_DIR"));
    let out_f = Command::new(bin).arg(&au16).output().unwrap();
    assert_eq!(out_f.status.code(), Some(0));
    let s_f = String::from_utf8(out_f.stdout).unwrap();
    assert_eq!(parse_json_strict(s_f.trim()).unwrap().get("verdict").unwrap().str(), "pass");
}
