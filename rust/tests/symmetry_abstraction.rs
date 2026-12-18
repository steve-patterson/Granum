//! Granum v0.3 integration tests: explicit symmetry, path-indexed transport, and
//! finite abstraction ("no silent abstractions").
#![allow(clippy::unwrap_used, clippy::indexing_slicing, clippy::panic, clippy::expect_used)]

use granum_kernel::checker::judge_claim_text;
use granum_kernel::kernel::measure::{axis, Pt};
use granum_kernel::kernel::projection::{Plurality, Projection};
use granum_kernel::kernel::relation::Rel;
use granum_kernel::library::abstraction::{
    alexandrov_profile, decimate, order_volume_count, verify_vertex_transitive, CoarsenCert, CoarsenMode,
    CongruenceCert, FiniteMachine, NondetQuotient,
};
use granum_kernel::library::symmetry::{
    presets, GrainMatrix, SiteSpec, Space, SymCert, SymKind, TransportCert, TransportEdge,
};
use granum_kernel::{
    BigInt, Bound, CertDetail, ErrorCode, Form, Grain, Kind, Order, Rat, Set, SiteId, Tern, Z,
};

fn px() -> Grain {
    Grain::unit("px").unwrap()
}
fn tick() -> Grain {
    Grain::unit("tick").unwrap()
}
fn z(v: i128, w: u32, g: Grain) -> Z {
    Z::new(v, w, g).unwrap()
}

fn spacetime_form() -> Form {
    let px2 = px().mul(&px()).unwrap();
    let c2 = px2.div(&tick().mul(&tick()).unwrap()).unwrap();
    Form::new(
        Some("spacetime_1p1".to_string()),
        vec![tick(), px()],
        px2,
        vec![vec![z(1, 4, c2), Z::lit(0).unwrap()], vec![Z::lit(0).unwrap(), z(-1, 4, Grain::one())]],
    )
    .unwrap()
}

#[test]
fn anisotropic_spacetime_form_and_mixed_grain_lorentz_boost() {
    let form = spacetime_form();
    assert_eq!(form.axis_grains(), &[tick(), px()]);
    let o = Pt::new(SiteId(0), vec![z(0, 8, tick()), z(0, 8, px())]).unwrap();
    let p = Pt::new(SiteId(0), vec![z(5, 8, tick()), z(3, 8, px())]).unwrap();
    let q = form.quad(&o, &p).unwrap();
    // 25 * px^2/tick^2 * tick^2 - 9 px^2 = 16 px^2
    assert_eq!(q.value(), 16);
    assert_eq!(q.grain(), &px().mul(&px()).unwrap());
    assert_eq!(q.kind(), Kind::Quad(form.id()));
    assert_eq!(q.site(), Some(SiteId(0)));
    // Anisotropic taxicab sums are refused.
    assert_eq!(granum_kernel::kernel::measure::path(&o, &p).unwrap_err().code, ErrorCode::GrainMismatch);
    // Time axis carries tick grain.
    assert_eq!(axis(0, &o, &p).unwrap().grain(), &tick());

    let space = Space::homogeneous(form, None).unwrap();
    let r54 = Rat::ratio(5, 4).unwrap();
    let r34 = Rat::ratio(3, 4).unwrap();
    let boost = GrainMatrix::new(
        vec![tick(), px()],
        vec![tick(), px()],
        vec![
            vec![(r54, Some(Grain::one())), (r34, Some(tick().div(&px()).unwrap()))],
            vec![(r34, Some(px().div(&tick()).unwrap())), (r54, Some(Grain::one()))],
        ],
    )
    .unwrap();
    let cert = SymCert::verify(&space, SiteId::HOMOGENEOUS, false, vec![boost.clone()], None).unwrap();
    assert_eq!(cert.kind(), &SymKind::Rational { regrain_factor: BigInt::from_i128(4) });
    // As a lattice symmetry the rational boost is refused.
    let e = SymCert::verify(&space, SiteId::HOMOGENEOUS, true, vec![boost], None).unwrap_err();
    assert_eq!(e.code, ErrorCode::CertificateInvalid(granum_kernel::kernel::error::CertDetail::SymForm));
}

#[test]
fn cross_site_quadrance_leak_is_closed_and_same_site_identity_holds() {
    let fb = presets::blue(px()).unwrap();
    let fr = presets::red(px()).unwrap();
    let fg = presets::green(px()).unwrap();
    let pt = |s: usize, x: i128, y: i128| Pt::new(SiteId(s), vec![z(x, 8, px()), z(y, 8, px())]).unwrap();
    let o0 = pt(0, 0, 0);
    let o1 = pt(1, 0, 0);
    let p = pt(0, 3, 4);
    let q = pt(1, 1, 2);

    let qp = fb.quad(&o0, &p).unwrap();
    let qq = fb.quad(&o1, &q).unwrap();
    let qp2 = qp.mul(&qp).unwrap();
    let qq2 = qq.mul(&qq).unwrap();
    assert_eq!(qp2.add(&qq2).unwrap_err().code, ErrorCode::UndeclaredSymmetry);
    assert_eq!(qp.mul(&qq).unwrap_err().code, ErrorCode::UndeclaredSymmetry);

    // Same site p: Q_b(p)^2 = Q_r(p)^2 + Q_g(p)^2.
    let qb = fb.quad(&o0, &p).unwrap();
    let qr = fr.quad(&o0, &p).unwrap();
    let qg = fg.quad(&o0, &p).unwrap();
    let lhs = qb.mul(&qb).unwrap();
    let rhs = qr.mul(&qr).unwrap().add(&qg.mul(&qg).unwrap()).unwrap();
    assert_eq!(lhs.value(), 625);
    assert_eq!(rhs.value(), 625);
    assert_eq!(lhs.kind(), Kind::None);
    assert!(lhs.eq_value(&rhs).unwrap());
    // Different forms at the same site do not add before squaring.
    assert_eq!(qb.add(&qr).unwrap_err().code, ErrorCode::KindMismatch);
}

#[test]
fn spreads_of_different_forms_are_kind_mismatch() {
    let fb = presets::blue(px()).unwrap();
    let fr = presets::red(px()).unwrap();
    let u = vec![z(1, 8, px()), z(0, 8, px())];
    let v = vec![z(3, 8, px()), z(4, 8, px())];
    let sb = presets::spread(&fb, SiteId(0), &u, &v).unwrap();
    let sr = presets::spread(&fr, SiteId(0), &u, &v).unwrap();
    assert_ne!(sb.kind(), sr.kind());
    assert_eq!(sb.add(&sr).unwrap_err().code, ErrorCode::KindMismatch);
    // Same spread across sites is an undeclared symmetry.
    let sb1 = presets::spread(&fb, SiteId(1), &u, &v).unwrap();
    assert_eq!(sb.add(&sb1).unwrap_err().code, ErrorCode::UndeclaredSymmetry);
}

#[test]
fn blue_quadrance_on_z8_keeps_width_2w_plus_3() {
    let fb = presets::blue(px()).unwrap();
    let o = Pt::homogeneous(vec![z(0, 8, px()), z(0, 8, px())]).unwrap();
    let p = Pt::homogeneous(vec![z(3, 8, px()), z(4, 8, px())]).unwrap();
    let q = fb.quad(&o, &p).unwrap();
    assert_eq!((q.value(), q.width()), (25, 19));
    // Unit entries act through tern_mul, which preserves width.
    assert_eq!(z(-7, 8, px()).tern_mul(Tern::Neg).width(), 8);
    assert_eq!(z(-7, 8, px()).tern_mul(Tern::Neg).value(), 7);
    assert_eq!(z(-7, 8, px()).tern_mul(Tern::Zero).value(), 0);
}

fn two_site_blue() -> Space {
    Space::new(vec![
        SiteSpec::new(presets::blue(px()).unwrap(), None).unwrap(),
        SiteSpec::new(presets::blue(px()).unwrap(), None).unwrap(),
    ])
    .unwrap()
}

fn gm(rows: Vec<Vec<(Rat, Option<Grain>)>>) -> GrainMatrix {
    GrainMatrix::new(vec![px(), px()], vec![px(), px()], rows).unwrap()
}

fn curved_loop() -> TransportCert {
    let one = Some(Grain::one());
    let id_m = gm(vec![vec![(Rat::ONE, one.clone()), (Rat::ZERO, None)], vec![(Rat::ZERO, None), (Rat::ONE, one.clone())]]);
    let rot90 = gm(vec![
        vec![(Rat::ZERO, None), (Rat::from_int(-1), one.clone())],
        vec![(Rat::ONE, one), (Rat::ZERO, None)],
    ]);
    TransportCert::verify(
        &two_site_blue(),
        vec![
            TransportEdge { from: SiteId(0), to: SiteId(1), map: id_m },
            TransportEdge { from: SiteId(1), to: SiteId(0), map: rot90 },
        ],
    )
    .unwrap()
}

#[test]
fn path_indexed_transport_exposes_holonomy_and_enables_cross_site_addition() {
    let tc = curved_loop();
    assert_eq!(tc.path(), &[SiteId(0), SiteId(1), SiteId(0)]);
    assert!(!tc.is_flat_loop().unwrap());
    let h = tc.holonomy().unwrap();
    assert!(!h.is_identity());
    assert_eq!(h.det().unwrap(), Rat::ONE);

    // A one-way transport 0 -> 1 has no holonomy (not a loop).
    let one = Some(Grain::one());
    let id_m = gm(vec![vec![(Rat::ONE, one.clone()), (Rat::ZERO, None)], vec![(Rat::ZERO, None), (Rat::ONE, one)]]);
    let open = TransportCert::verify(&two_site_blue(), vec![TransportEdge { from: SiteId(0), to: SiteId(1), map: id_m }]).unwrap();
    assert!(open.holonomy().is_err());
    assert_eq!(open.path(), &[SiteId(0), SiteId(1)]);

    let fb = presets::blue(px()).unwrap();
    let p0 = Pt::new(SiteId(0), vec![z(3, 8, px()), z(4, 8, px())]).unwrap();
    let o0 = Pt::new(SiteId(0), vec![z(0, 8, px()), z(0, 8, px())]).unwrap();
    let p1 = Pt::new(SiteId(1), vec![z(5, 8, px()), z(12, 8, px())]).unwrap();
    let o1 = Pt::new(SiteId(1), vec![z(0, 8, px()), z(0, 8, px())]).unwrap();
    let q0 = fb.quad(&o0, &p0).unwrap();
    let q1 = fb.quad(&o1, &p1).unwrap();
    assert_eq!(q0.add(&q1).unwrap_err().code, ErrorCode::UndeclaredSymmetry);
    let moved = open.transport_quad(&q0).unwrap();
    assert_eq!(moved.site(), Some(SiteId(1)));
    assert_eq!(moved.value(), 25);
    assert_eq!(moved.add(&q1).unwrap().value(), 194);
    // Transporting from the wrong site fails.
    assert_eq!(open.transport_quad(&q1).unwrap_err().code, ErrorCode::UndeclaredSymmetry);
}

#[test]
fn plurality_and_projection_ledgers() {
    let pl = Plurality::new(vec!["1a".into(), "1b".into()]).unwrap();
    assert_eq!(pl.combine_without_projection(0, 1).unwrap_err().code, ErrorCode::UndeclaredAbstraction);
    assert_eq!(Plurality::canonical(3).len(), 3);

    let pi = Projection::new(2, vec![0, 1, 0, 1, 1]).unwrap();
    let rec = pi.classify_recoverable(8).unwrap();
    assert_eq!(rec.counts().counts(), &[2, 3]);
    assert_eq!(rec.fibers(), &[vec![0, 2], vec![1, 3, 4]]);
    let lossy = pi.classify_lossy(8, "parity label dropped").unwrap();
    assert_eq!(lossy.counts().counts(), &[2, 3]);
    assert_eq!(lossy.dropped(), "parity label dropped");
    assert_eq!(pi.classify_lossy(8, "").unwrap_err().code, ErrorCode::UndeclaredAbstraction);
    assert_eq!(pi.classify_lossy(8, "   ").unwrap_err().code, ErrorCode::UndeclaredAbstraction);

    let count = Projection::count(5).unwrap();
    assert_eq!(count.codomain(), 1);
    assert!(!count.is_injective());
    assert_eq!(count.classify_recoverable(8).unwrap().counts().counts(), &[5]);
    assert!(Projection::new(3, vec![0, 1, 2]).unwrap().is_injective());
    assert!(Projection::new(2, vec![0, 2]).is_err());
}

fn diamond() -> Order {
    let mut r = Rel::empty(4);
    for &(a, b) in &[(0, 0), (1, 1), (2, 2), (3, 3), (0, 1), (0, 2), (0, 3), (1, 3), (2, 3)] {
        r.insert(a, b).unwrap();
    }
    Order::order(r).unwrap()
}

#[test]
fn congruence_nondet_quotient_and_worst_case_interval() {
    let m4 = FiniteMachine::new(4, 1, vec![vec![1], vec![2], vec![3], vec![0]]).unwrap();
    let parity = Projection::new(2, vec![0, 1, 0, 1]).unwrap();
    let cert = CongruenceCert::verify(&m4, &parity).unwrap();
    assert_eq!(cert.quotient().step(0, 0).unwrap(), 1);
    assert_eq!(cert.quotient().step(1, 0).unwrap(), 0);

    let bad = Projection::new(2, vec![0, 0, 1, 1]).unwrap();
    let e = CongruenceCert::verify(&m4, &bad).unwrap_err();
    assert_eq!(e.code, ErrorCode::CertificateInvalid(granum_kernel::kernel::error::CertDetail::Congruence));
    assert!(e.detail.contains("[rep=0, disagree=1, input=0]"));
    assert_eq!(e.counterexample.as_deref(), Some(&[0, 1, 0][..]));

    let nq = NondetQuotient::from_projection(&m4, &bad).unwrap();
    let mut s0 = Set::empty(2);
    s0.insert(0).unwrap();
    let next = nq.step_set(&s0, 0).unwrap();
    assert!(next.contains(0).unwrap() && next.contains(1).unwrap());
    let obs = vec![Rat::from_int(10), Rat::from_int(20), Rat::from_int(50), Rat::from_int(100)];
    let est = nq.observable_interval(&s0, &obs).unwrap();
    assert_eq!(est.n().value(), 2);
    assert_eq!(*est.declassify_for_report(), Rat::from_int(15));
    match est.bound() {
        Bound::Interval { lo, hi } => {
            assert_eq!(*lo, Rat::from_int(10));
            assert_eq!(*hi, Rat::from_int(20));
        }
        _ => panic!("expected an interval bound"),
    }
}

#[test]
fn coarsening_decimation_alexandrov_and_vertex_transitivity() {
    let ord = diamond();
    let pi = Projection::new(3, vec![0, 1, 1, 2]).unwrap();
    let weak = CoarsenCert::verify(&ord, &pi, CoarsenMode::WeakAcyclic).unwrap();
    assert_eq!(weak.mode(), CoarsenMode::WeakAcyclic);
    let strong = CoarsenCert::verify(&ord, &pi, CoarsenMode::StrongCongruent).unwrap();
    assert_eq!(strong.mode(), CoarsenMode::StrongCongruent);
    assert!(strong.coarse_order().le(0, 2).unwrap());
    assert!(!strong.coarse_order().le(2, 0).unwrap());
    assert_eq!(order_volume_count(&ord, &pi, 8).unwrap().counts(), &[1, 2, 1]);

    // Weak-only: {0,1} merged? Use a coarsening where strong fails but weak passes:
    // merge nothing is trivially strong. Merge 1 with 3? cycle. Instead chain 0<1<2 with 0,2 merged -> cycle.
    let cyc = Projection::new(2, vec![0, 1, 1, 0]).unwrap();
    for mode in [CoarsenMode::WeakAcyclic, CoarsenMode::StrongCongruent] {
        let e = CoarsenCert::verify(&ord, &cyc, mode).unwrap_err();
        assert_eq!(e.code, ErrorCode::CertificateInvalid(granum_kernel::kernel::error::CertDetail::CoarsenOrder));
    }

    let dec = decimate(&ord, &[0, 1, 3]).unwrap();
    assert_eq!(dec.n(), 3);
    assert!(dec.le(0, 2).unwrap());
    assert!(decimate(&ord, &[0, 1, 1]).is_err());

    let (past, future) = alexandrov_profile(&ord, 3).unwrap();
    assert_eq!(past, vec![2, 0, 1]);
    assert!(future.is_empty());
    let (past0, future0) = alexandrov_profile(&ord, 0).unwrap();
    assert!(past0.is_empty());
    assert_eq!(future0, vec![2, 0, 1]);

    let c4 = vec![vec![1, 3], vec![0, 2], vec![1, 3], vec![0, 2]];
    verify_vertex_transitive(&c4, &[vec![1, 2, 3, 0]]).unwrap();
    // Reflection alone does not move 0 around the whole cycle.
    assert!(verify_vertex_transitive(&c4, &[vec![0, 3, 2, 1]]).is_err());
    // A non-automorphism is rejected.
    assert!(verify_vertex_transitive(&c4, &[vec![1, 0, 2, 3]]).is_err());
}

#[test]
fn strong_congruence_is_stricter_than_weak_acyclicity() {
    // Chain 0 < 1 < 2 < 3. Projection: 0->0, 1->1, 2->0, 3->1 gives quotient 0<1<0? Let's check:
    // 0<1 so class0<class1; 1<2 so class1<class0 -> cycle. Use instead a 5-element order.
    // Diamond with an extra element 4 above 3 is still fine. Construct: classes {0,3}?? cycle.
    // V-shape: 0 < 1, 0 < 2, 2 < 3. Merge 1 and 3? 
    let mut r = Rel::empty(4);
    for &(a, b) in &[(0, 0), (1, 1), (2, 2), (3, 3), (0, 1), (0, 2), (2, 3), (0, 3)] {
        r.insert(a, b).unwrap();
    }
    let ord = Order::order(r).unwrap();
    // Merge 1 and 2 into class 1: quotient 0 < 1 < ? class of 3 = 2. Weak acyclic.
    // Strong fails: class 0 -> class 1: 0 < 1 holds but is 0 < 2? yes. class1 -> class2: 1 < 3? no.
    let pi = Projection::new(3, vec![0, 1, 1, 2]).unwrap();
    CoarsenCert::verify(&ord, &pi, CoarsenMode::WeakAcyclic).unwrap();
    let e = CoarsenCert::verify(&ord, &pi, CoarsenMode::StrongCongruent).unwrap_err();
    assert_eq!(e.code, ErrorCode::CertificateInvalid(granum_kernel::kernel::error::CertDetail::CoarsenOrder));
}

// ----------------------------------------------------------------------------- checker JSON

fn verdict(check: &str) -> (String, Option<String>, String) {
    let text = format!(r#"{{"id":"GEO","spec":"0.5","check":{check}}}"#);
    let o = judge_claim_text(&text);
    (o.verdict.to_string(), o.tag, o.reason)
}

const SPACETIME: &str = r#"{"axes":["tick","px"],"form":{"grain":"px^2","tag":"spacetime_1p1","M":[["1@px^2/tick^2",0],[0,"-1@1"]]}}"#;

#[test]
fn checker_symmetry_claims() {
    let boost = format!(
        r#"{{"method":"symmetry","space":{SPACETIME},"site":0,"kind":"rational","generators":[[["5/4@1","3/4@tick/px"],["3/4@px/tick","5/4@1"]]],"expect":{{"regrain_factor":4}}}}"#
    );
    let (v, _, why) = verdict(&boost);
    assert_eq!(v, "pass", "{why}");
    let wrong = boost.replace("\"regrain_factor\":4", "\"regrain_factor\":5");
    assert_eq!(verdict(&wrong).0, "reject");
    let lattice = boost.replace("\"rational\"", "\"lattice\"");
    let (v, tag, _) = verdict(&lattice);
    assert_eq!(v, "reject");
    assert_eq!(tag.as_deref(), Some("CertificateInvalid[sym-form]"));

    let d4 = r#"{"method":"symmetry","space":{"axes":["px","px"],"form":{"preset":"blue","grain":"px"},"stencil":[[1,0],[-1,0],[0,1],[0,-1]]},"site":0,"kind":"lattice","generators":[[[0,"-1@1"],["1@1",0]],[["1@1",0],[0,"-1@1"]]],"expect":{"group_order":8}}"#;
    let (v, _, why) = verdict(d4);
    assert_eq!(v, "pass", "{why}");
}

#[test]
fn checker_transport_claims() {
    let space = r#"{"sites":[{"axes":["px","px"],"form":{"preset":"blue","grain":"px"}},{"axes":["px","px"],"form":{"preset":"blue","grain":"px"}}]}"#;
    let loop_claim = format!(
        r#"{{"method":"transport","space":{space},"edges":[{{"from":0,"to":1,"map":[["1@1",0],[0,"1@1"]]}},{{"from":1,"to":0,"map":[[0,"-1@1"],["1@1",0]]}}],"expect":{{"flat_loop":false,"holonomy":[[0,"-1@1"],["1@1",0]]}}}}"#
    );
    let (v, _, why) = verdict(&loop_claim);
    assert_eq!(v, "pass", "{why}");
    let flat = loop_claim.replace("\"flat_loop\":false", "\"flat_loop\":true");
    assert_eq!(verdict(&flat).0, "reject");

    // Non-isometric transport (scaling) is refused.
    let bad = format!(
        r#"{{"method":"transport","space":{space},"edges":[{{"from":0,"to":1,"map":[["2@1",0],[0,"2@1"]]}}]}}"#
    );
    let (v, tag, _) = verdict(&bad);
    assert_eq!(v, "reject");
    assert_eq!(tag.as_deref(), Some("CertificateInvalid[sym-transport]"));

    // Fractional form entries are a format error (M is grained integers).
    let frac = r#"{"method":"symmetry","space":{"axes":["px","px"],"form":{"grain":"px^2","M":[["1/2@1",0],[0,"1@1"]]}},"site":0,"kind":"lattice","generators":[[["1@1",0],[0,"1@1"]]]}"#;
    assert_eq!(verdict(frac).0, "format_error");
}

#[test]
fn checker_abstraction_claims() {
    let cases: Vec<(&str, &str)> = vec![
        (r#"{"method":"abstraction","projection":{"codomain":2,"map":[0,1,0,1],"mode":"recoverable"},"target":{"kind":"congruence","step":[[1],[2],[3],[0]],"expect":{"quotient_step":[[1],[0]]}}}"#, "pass"),
        (r#"{"method":"abstraction","projection":{"codomain":2,"map":[0,0,1,1],"mode":"recoverable"},"target":{"kind":"congruence","step":[[1],[2],[3],[0]]}}"#, "reject"),
        (r#"{"method":"abstraction","projection":{"codomain":2,"map":[0,0,1,1],"mode":"lossy","dropped":"low bit"},"target":{"kind":"nondet_quotient","step":[[1],[2],[3],[0]],"observable":[10,20,50,100],"active":[[0]],"expect":{"transitions":[[[0,1]],[[0,1]]],"intervals":[[10,20]]}}}"#, "pass"),
        (r#"{"method":"abstraction","projection":{"codomain":2,"map":[0,0,1,1],"mode":"lossy","dropped":""},"target":{"kind":"nondet_quotient","step":[[1],[2],[3],[0]]}}"#, "reject"),
        (r#"{"method":"abstraction","projection":{"codomain":3,"map":[0,1,1,2],"mode":"recoverable"},"target":{"kind":"coarsen_order","mode":"strong_congruent","order":[[1,1,1,1],[0,1,0,1],[0,0,1,1],[0,0,0,1]],"expect":{"quotient_order":[[1,1,1],[0,1,1],[0,0,1]]}}}"#, "pass"),
        (r#"{"method":"abstraction","projection":{"codomain":2,"map":[0,1,1,0],"mode":"recoverable"},"target":{"kind":"coarsen_order","mode":"weak_acyclic","order":[[1,1,1,1],[0,1,0,1],[0,0,1,1],[0,0,0,1]]}}"#, "reject"),
        (r#"{"method":"abstraction","projection":{"codomain":3,"map":[0,1,1,2],"mode":"recoverable"},"target":{"kind":"coarsen_order","mode":"volume_only","order":[[1,1,1,1],[0,1,0,1],[0,0,1,1],[0,0,0,1]],"expect":{"counts":[1,2,1]}}}"#, "pass"),
        (r#"{"method":"abstraction","target":{"kind":"coarsen_order","mode":"decimate","order":[[1,1,1,1],[0,1,0,1],[0,0,1,1],[0,0,0,1]],"inclusion":[0,1,3],"expect":{"quotient_order":[[1,1,1],[0,1,1],[0,0,1]]}}}"#, "pass"),
        (r#"{"method":"abstraction","target":{"kind":"coarsen_order","mode":"decimate","order":[[1,1,1,1],[0,1,0,1],[0,0,1,1],[0,0,0,1]],"inclusion":[0,1,1]}}"#, "reject"),
        (r#"{"method":"abstraction","target":{"kind":"alexandrov_profile","order":[[1,1,1,1],[0,1,0,1],[0,0,1,1],[0,0,0,1]],"event":3,"expect":{"past_profile":[2,0,1],"future_profile":[]}}}"#, "pass"),
        (r#"{"method":"abstraction","target":{"kind":"vertex_transitive","adjacency":[[1,3],[0,2],[1,3],[0,2]],"generators":[[1,2,3,0]]}}"#, "pass"),
        (r#"{"method":"abstraction","target":{"kind":"vertex_transitive","adjacency":[[1,3],[0,2],[1,3],[0,2]],"generators":[[0,3,2,1]]}}"#, "reject"),
    ];
    for (c, want) in &cases {
        let (v, tag, why) = verdict(c);
        assert_eq!(v, *want, "claim {c}\n got {v} {tag:?}: {why}");
    }
    assert_eq!(verdict(cases[1].0).1.as_deref(), Some("CertificateInvalid[congruence]"));
    assert_eq!(verdict(cases[3].0).1.as_deref(), Some("UndeclaredAbstraction"));
}

#[test]
fn rust_composable_space_presets_and_verified_helpers() {
    // 1. Euclidean 2D + axial stencil + verified D4 lattice symmetry.
    let sq = Space::euclidean_2d(px()).unwrap().with_stencil(Some(presets::axial_stencil(2).unwrap())).unwrap();
    let d4 = presets::d4_lattice_sym(&sq, SiteId::HOMOGENEOUS).unwrap();
    assert_eq!(d4.kind(), &SymKind::Lattice);
    assert_eq!(d4.group_order(), Some(8));

    // 2. Hexagonal 2D + 6-neighbor stencil + verified D6 lattice symmetry (order 12).
    let hex = Space::hexagonal_2d(px()).unwrap().with_stencil(Some(presets::hexagonal_stencil())).unwrap();
    let d6 = presets::hex_lattice_sym(&hex, SiteId::HOMOGENEOUS).unwrap();
    assert_eq!(d6.kind(), &SymKind::Lattice);
    assert_eq!(d6.group_order(), Some(12));
    // D4 fails honestly on a hexagonal form.
    assert_eq!(
        presets::d4_lattice_sym(&hex, SiteId::HOMOGENEOUS).unwrap_err().code,
        ErrorCode::CertificateInvalid(CertDetail::SymForm)
    );

    // 3. Replicating a preset across sites + flat transport loop + per-site customization.
    let flat3 = Space::euclidean_2d(px()).unwrap().with_sites(3).unwrap();
    let ft = presets::flat_transport(&flat3, &[SiteId(0), SiteId(1), SiteId(2), SiteId(0)]).unwrap();
    assert!(ft.is_flat_loop().unwrap());

    // Customizing site 1 to relativistic red breaks flat transport 0 -> 1 honestly.
    let mixed = flat3.clone().with_site_form(SiteId(1), presets::red(px()).unwrap()).unwrap();
    assert_eq!(
        presets::flat_transport(&mixed, &[SiteId(0), SiteId(1)]).unwrap_err().code,
        ErrorCode::CertificateInvalid(CertDetail::SymTransport)
    );
    // Customizing site 1's stencil breaks stencil-preserving transport 0 -> 1.
    let st_diff = Space::euclidean_2d(px())
        .unwrap()
        .with_sites(2)
        .unwrap()
        .with_stencil(Some(presets::axial_stencil(2).unwrap()))
        .unwrap()
        .with_site_stencil(SiteId(1), Some(vec![vec![1, 0], vec![-1, 0]]))
        .unwrap();
    assert_eq!(
        presets::flat_transport(&st_diff, &[SiteId(0), SiteId(1)]).unwrap_err().code,
        ErrorCode::CertificateInvalid(CertDetail::SymStencil)
    );

    // with_sites refuses 0 or already multi-site spaces.
    assert_eq!(Space::euclidean_2d(px()).unwrap().with_sites(0).unwrap_err().code, ErrorCode::WidthMismatch);
    assert_eq!(flat3.with_sites(2).unwrap_err().code, ErrorCode::WidthMismatch);

    // 4. Minkowski 1+1D and 1+3D presets with mixed (tick, px) grains.
    let m11 = Space::minkowski_1_1(tick(), px()).unwrap();
    let t_per_px = tick().div(&px()).unwrap();
    let px_per_t = px().div(&tick()).unwrap();
    let boost = GrainMatrix::new(
        vec![tick(), px()],
        vec![tick(), px()],
        vec![
            vec![(Rat::ratio(5, 4).unwrap(), Some(Grain::one())), (Rat::ratio(3, 4).unwrap(), Some(t_per_px))],
            vec![(Rat::ratio(3, 4).unwrap(), Some(px_per_t)), (Rat::ratio(5, 4).unwrap(), Some(Grain::one()))],
        ],
    )
    .unwrap();
    let lcert = SymCert::verify(&m11, SiteId::HOMOGENEOUS, false, vec![boost], None).unwrap();
    assert_eq!(lcert.kind(), &SymKind::Rational { regrain_factor: BigInt::from_i128(4) });

    let m13 = Space::minkowski_1_3(tick(), px()).unwrap();
    assert_eq!(m13.site(SiteId::HOMOGENEOUS).unwrap().axis_grains(), &[tick(), px(), px(), px()]);
    let e3 = Space::euclidean_3d(px()).unwrap();
    assert_eq!(e3.site(SiteId::HOMOGENEOUS).unwrap().form().dim(), 3);
    let _ = (Space::red_2d(px()).unwrap(), Space::green_2d(px()).unwrap(), Space::hyperbolic_3d(px()).unwrap());
}

#[test]
fn checker_toggleable_space_presets_and_overrides() {
    // 1. Homogeneous euclidean_2d + axial stencil + D4 symmetry.
    let sq = r#"{"method":"symmetry","space":{"preset":"euclidean_2d","grain":"px","stencil":"axial"},"site":0,"kind":"lattice","generators":[[[0,"-1@1"],["1@1",0]],[["1@1",0],[0,"-1@1"]]],"expect":{"group_order":8}}"#;
    let (v, _, why) = verdict(sq);
    assert_eq!(v, "pass", "{why}");

    // 2. Hexagonal 2D + hexagonal stencil + D6 symmetry (order 12).
    let hex = r#"{"method":"symmetry","space":{"preset":"hexagonal_2d","grain":"px","stencil":"hexagonal"},"site":0,"kind":"lattice","generators":[[[0,"-1@1"],["1@1","1@1"]],[[0,"1@1"],["1@1",0]]],"expect":{"group_order":12}}"#;
    let (v, _, why) = verdict(hex);
    assert_eq!(v, "pass", "{why}");

    // 3. Replicated 2-site euclidean_2d preset with curved holonomy loop.
    let loop_preset = r#"{"method":"transport","space":{"preset":"euclidean_2d","grain":"px","sites":2},"edges":[{"from":0,"to":1,"map":[["1@1",0],[0,"1@1"]]},{"from":1,"to":0,"map":[[0,"-1@1"],["1@1",0]]}],"expect":{"flat_loop":false,"holonomy":[[0,"-1@1"],["1@1",0]]}}"#;
    let (v, _, why) = verdict(loop_preset);
    assert_eq!(v, "pass", "{why}");

    // 4. Minkowski 1+1D with mixed time_grain/space_grain + rational Lorentz boost.
    let m11 = r#"{"method":"symmetry","space":{"preset":"minkowski_1_1","time_grain":"tick","space_grain":"px"},"site":0,"kind":"rational","generators":[[["5/4@1","3/4@tick/px"],["3/4@px/tick","5/4@1"]]],"expect":{"regrain_factor":4}}"#;
    let (v, _, why) = verdict(m11);
    assert_eq!(v, "pass", "{why}");

    // 5. Minkowski 1+3D with default dimensionless grain ("1") + spatial (x,y) 90-degree rotation.
    let m13 = r#"{"method":"symmetry","space":{"preset":"minkowski_1_3"},"site":0,"kind":"lattice","generators":[[["1@1",0,0,0],[0,0,"-1@1",0],[0,"1@1",0,0],[0,0,0,"1@1"]]],"expect":{"group_order":4}}"#;
    let (v, _, why) = verdict(m13);
    assert_eq!(v, "pass", "{why}");

    // 6. Euclidean 3D + axial stencil + cyclic axis permutation (order 3).
    let e3 = r#"{"method":"symmetry","space":{"preset":"euclidean_3d","stencil":"axial"},"site":0,"kind":"lattice","generators":[[[0,0,"1@1"],["1@1",0,0],[0,"1@1",0]]],"expect":{"group_order":3}}"#;
    let (v, _, why) = verdict(e3);
    assert_eq!(v, "pass", "{why}");

    // 7. Per-site override: start from 2-site euclidean_2d, override site 1 to red_2d.
    let ov_space = r#"{"preset":"euclidean_2d","grain":"px","sites":2,"overrides":{"1":{"axes":["px","px"],"form":{"preset":"red","grain":"px"}}}}"#;
    // Identity transport 0 -> 1 fails with CertificateInvalid[sym-transport].
    let ov_bad_tr = format!(r#"{{"method":"transport","space":{ov_space},"edges":[{{"from":0,"to":1,"map":[["1@1",0],[0,"1@1"]]}}]}}"#);
    let (v, tag, _) = verdict(&ov_bad_tr);
    assert_eq!(v, "reject");
    assert_eq!(tag.as_deref(), Some("CertificateInvalid[sym-transport]"));
    // Site 1 accepts red reflection diag(1, -1).
    let ov_site1_sym = format!(r#"{{"method":"symmetry","space":{ov_space},"site":1,"kind":"lattice","generators":[[["1@1",0],[0,"-1@1"]]]}}"#);
    assert_eq!(verdict(&ov_site1_sym).0, "pass");

    // 8. Format & bounds guards on preset spaces.
    for bad_space in [
        r#"{"preset":"unknown_space"}"#,
        r#"{"preset":"euclidean_2d","time_grain":"tick","space_grain":"px"}"#,
        r#"{"preset":"minkowski_1_1","time_grain":"tick"}"#,
        r#"{"preset":"minkowski_1_1","grain":"px","time_grain":"tick","space_grain":"px"}"#,
        r#"{"preset":"euclidean_3d","stencil":"hexagonal"}"#,
        r#"{"preset":"euclidean_2d","sites":257}"#,
        r#"{"preset":"euclidean_2d","sites":2,"overrides":{"01":{"axes":["1","1"],"form":{"preset":"red","grain":"1"}}}}"#,
        r#"{"preset":"euclidean_2d","sites":2,"overrides":{"abc":{"axes":["1","1"],"form":{"preset":"red","grain":"1"}}}}"#,
    ] {
        let claim = format!(r#"{{"method":"symmetry","space":{bad_space},"site":0,"kind":"lattice","generators":[[["1@1",0],[0,"1@1"]]]}}"#);
        let (v, _, why) = verdict(&claim);
        assert_eq!(v, "format_error", "expected format_error for {bad_space}, got {v}: {why}");
    }

    // Out-of-range override key returns WidthMismatch.
    let oob = r#"{"method":"symmetry","space":{"preset":"euclidean_2d","sites":2,"overrides":{"5":{"axes":["1","1"],"form":{"preset":"red","grain":"1"}}}},"site":0,"kind":"lattice","generators":[[["1@1",0],[0,"1@1"]]]}"#;
    let (v, tag, _) = verdict(oob);
    assert_eq!(v, "reject");
    assert_eq!(tag.as_deref(), Some("WidthMismatch"));
}

#[test]
fn review_v051_abstraction_strict_mode_decoding_v10_v11_v15_b13() {
    // V10 / V11: `inclusion` is forbidden on non-decimate coarsen_order modes.
    let v10 = r#"{"method":"abstraction","projection":{"codomain":1,"map":[0],"mode":"recoverable"},"target":{"kind":"coarsen_order","mode":"weak_acyclic","order":[[1]],"inclusion":"not a list"}}"#;
    assert_eq!(verdict(v10).0, "format_error");

    let v11 = r#"{"method":"abstraction","projection":{"codomain":1,"map":[0],"mode":"recoverable"},"target":{"kind":"coarsen_order","mode":"weak_acyclic","order":[[1]],"inclusion":[99]}}"#;
    assert_eq!(verdict(v11).0, "format_error");

    // V15: `projection` is forbidden on `decimate` and `vertex_transitive`.
    let v15 = r#"{"method":"abstraction","projection":{"codomain":1,"map":[0],"mode":"recoverable"},"target":{"kind":"coarsen_order","mode":"decimate","order":[[1]],"inclusion":[0]}}"#;
    assert_eq!(verdict(v15).0, "format_error");

    // `dropped` is forbidden when `projection.mode == "recoverable"`.
    let rec_drop = r#"{"method":"abstraction","projection":{"codomain":1,"map":[0],"mode":"recoverable","dropped":"ignored"},"target":{"kind":"coarsen_order","mode":"weak_acyclic","order":[[1]]}}"#;
    assert_eq!(verdict(rec_drop).0, "format_error");

    // B13: projection codomain > 256 returns skip (work budget).
    let b13 = r#"{"method":"abstraction","projection":{"codomain":257,"map":[0],"mode":"recoverable"},"target":{"kind":"coarsen_order","mode":"volume_only","order":[[1]]}}"#;
    assert_eq!(verdict(b13).0, "skip");
}
