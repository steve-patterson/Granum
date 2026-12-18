//! Pure Rust kernel & library hardening regression tests (zero legacy JSON).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing, clippy::panic)]

use granum_kernel::checker::json::parse_json_strict;
use granum_kernel::kernel::fp::{is_prime, Field};
use granum_kernel::kernel::measure::Pt;
use granum_kernel::kernel::process::{bounded_live, Emit, Process};
use granum_kernel::kernel::projection::{Plurality, Projection};
use granum_kernel::kernel::relation::Rel;
use granum_kernel::library::abstraction::{FiniteMachine, NondetQuotient};
use granum_kernel::library::chromo;
use granum_kernel::library::estreg;
use granum_kernel::library::field::ExactField;
use granum_kernel::library::growth::{self, Dynamics, Grow, GrowInput, GrowInvariants, GrowState};
use granum_kernel::library::mpoly::{self, NzDomain, Poly, RatFn, Sos, SosCert};
use granum_kernel::library::orders;
use granum_kernel::library::symmetry::{
    presets, GrainMatrix, SiteSpec, Space, SymCert, TransportCert, TransportEdge,
};
use granum_kernel::{CertDetail, ErrorCode, Est, Form, Fp, Grain, Order, Rat, Set, SiteId, Z};

fn px() -> Grain {
    Grain::unit("px").unwrap()
}

#[test]
fn sos_rejects_unvalidated_constraints_and_undeclared_poles() {
    let neg1 = RatFn::<Rat>::from_int(&(), -1).unwrap();
    let one = RatFn::<Rat>::from_int(&(), 1).unwrap();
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

    // Undeclared denominator pole in squares rejected.
    let x = RatFn::<Rat>::poly(Poly::var(&(), 0).unwrap()).unwrap();
    let inv_x = RatFn::ratio(Poly::constant(Rat::ONE), Poly::var(&(), 0).unwrap()).unwrap();
    let pole_cert = SosCert {
        multiplier: one.clone(),
        multiplier_sos: None,
        squares: Sos { terms: vec![(Rat::ONE, inv_x)] },
        constraints: vec![],
        uses_hypotheses: vec![],
    };
    let target = RatFn::ratio(Poly::constant(Rat::ONE), Poly::var(&(), 0).unwrap().mul(&Poly::var(&(), 0).unwrap()).unwrap()).unwrap();
    assert_eq!(
        mpoly::sos_check(&target, &pole_cert, &[], &[]).unwrap_err().code,
        ErrorCode::CertificateInvalid(CertDetail::Sos)
    );
    let _ = x;
}

#[test]
fn transport_quad_enforces_from_grain_and_shape_before_det() {
    let f_px = presets::blue(px()).unwrap();
    let sp = Space::new(vec![SiteSpec::new(f_px.clone(), None).unwrap(), SiteSpec::new(f_px, None).unwrap()]).unwrap();
    let axes = vec![px(), px()];
    let id = GrainMatrix::new(
        axes.clone(),
        axes.clone(),
        vec![
            vec![(Rat::ONE, Some(Grain::one())), (Rat::ZERO, None)],
            vec![(Rat::ZERO, None), (Rat::ONE, Some(Grain::one()))],
        ],
    )
    .unwrap();
    let tc = TransportCert::verify(&sp, vec![TransportEdge { from: SiteId(0), to: SiteId(1), map: id }]).unwrap();
    let p0 = Pt::new(SiteId(0), vec![Z::new(3, 8, px()).unwrap(), Z::new(4, 8, px()).unwrap()]).unwrap();
    let p1 = Pt::new(SiteId(0), vec![Z::new(0, 8, px()).unwrap(), Z::new(0, 8, px()).unwrap()]).unwrap();
    let q_px2 = sp.site(SiteId(0)).unwrap().form().quad(&p0, &p1).unwrap();
    assert!(tc.transport_quad(&q_px2).is_ok());

    let q_regrained = q_px2.regrain(2).unwrap();
    assert_eq!(tc.transport_quad(&q_regrained).unwrap_err().code, ErrorCode::GrainMismatch);

    // Non-square matrix returns SymForm (not WidthMismatch from det()).
    let nonsq = GrainMatrix::new(
        axes,
        vec![px()],
        vec![vec![(Rat::ONE, Some(Grain::one()))], vec![(Rat::ZERO, None)]],
    )
    .unwrap();
    assert_eq!(
        SymCert::verify(&sp, SiteId(0), true, vec![nonsq], None).unwrap_err().code,
        ErrorCode::CertificateInvalid(CertDetail::SymForm)
    );
}

#[test]
fn sealing_plurality_lossy_ledger_and_binary_tree_dot() {
    // Plurality rejects empty/whitespace/duplicate labels; Projection::apply_to works.
    assert_eq!(Plurality::new(vec!["".to_string()]).unwrap_err().code, ErrorCode::NotCanonical);
    assert_eq!(Plurality::new(vec!["  ".to_string()]).unwrap_err().code, ErrorCode::NotCanonical);
    assert_eq!(
        Plurality::new(vec!["a".to_string(), "a".to_string()]).unwrap_err().code,
        ErrorCode::NotCanonical
    );
    let plur = Plurality::new(vec![
        "a".to_string(),
        "b".to_string(),
        "c".to_string(),
        "d".to_string(),
    ])
    .unwrap();
    let pi = Projection::new(2, vec![0, 1, 0, 1]).unwrap();
    assert_eq!(pi.apply_to(&plur).unwrap(), vec![vec!["a", "c"], vec!["b", "d"]]);

    let lossy = pi.classify_lossy(8, "odd/even identity").unwrap();
    assert_eq!(lossy.domain(), 4);
    assert_eq!(lossy.codomain(), 2);
    assert_eq!(lossy.dropped(), "odd/even identity");

    // Rat::frac checks site before kind/grain.
    let q_site = presets::blue(px())
        .unwrap()
        .quad(
            &Pt::new(SiteId(0), vec![Z::new(1, 8, px()).unwrap(), Z::new(0, 8, px()).unwrap()]).unwrap(),
            &Pt::new(SiteId(0), vec![Z::new(0, 8, px()).unwrap(), Z::new(0, 8, px()).unwrap()]).unwrap(),
        )
        .unwrap();
    assert_eq!(Rat::frac(&q_site).unwrap_err().code, ErrorCode::UndeclaredSymmetry);

    // Form::dot_vec binary-tree fold keeps width bounded on 8D identity form.
    let f8 = presets::euclidean(8, px()).unwrap();
    let v8: Vec<Z> = (0..8).map(|_| Z::new(1, 8, px()).unwrap()).collect();
    let d8 = f8.dot_vec(SiteId(0), &v8, &v8).unwrap();
    assert_eq!(d8.value(), 8);
    assert!(d8.width() <= 20, "expected clog2 fold width <= 20, got {}", d8.width());
}

#[test]
fn chromo_order_process_abstraction_mpoly_and_dos_guards() {
    // chromo dimension & matrix checks.
    assert_eq!(chromo::Q_b(&[Rat::ONE], &[Rat::ZERO]).unwrap_err().code, ErrorCode::WidthMismatch);
    assert_eq!(
        chromo::dot(
            chromo::Form::Matrix(&[vec![Rat::ONE, Rat::ZERO], vec![Rat::ONE, Rat::ONE]]),
            &[Rat::ONE, Rat::ZERO],
            &[Rat::ONE, Rat::ZERO],
        )
        .unwrap_err()
        .code,
        ErrorCode::NotCanonical
    );

    // Order::lt(k, k) out of bounds.
    let po = Order::order(Rel::identity(2)).unwrap();
    assert_eq!(po.lt(5, 5).unwrap_err().code, ErrorCode::Overflow);

    // bounded_live checks Emit::Halt before psi.
    struct HaltsImmediately;
    impl Process for HaltsImmediately {
        type State = usize;
        type Input = ();
        type Out = ();
        type Wide = ();
        fn init(&self) -> usize { 0 }
        fn step(&self, s: usize, _: &()) -> (usize, Emit<(), ()>) {
            (s, Emit::Halt(ErrorCode::Overflow))
        }
    }
    assert_eq!(
        bounded_live(&HaltsImmediately, Some(3), &[(), (), ()], |_, _| true).unwrap_err().code,
        ErrorCode::Overflow
    );

    // NondetQuotient::observable_interval checks active universe.
    let mc = FiniteMachine::new(4, 1, vec![vec![1], vec![2], vec![3], vec![0]]).unwrap();
    let pi = Projection::new(2, vec![0, 0, 1, 1]).unwrap();
    let nq = NondetQuotient::from_projection(&mc, &pi).unwrap();
    let wrong_set = Set::from_members(3, &[0]).unwrap();
    assert_eq!(
        nq.observable_interval(&wrong_set, &[Rat::ONE; 4]).unwrap_err().code,
        ErrorCode::WidthMismatch
    );

    // Cross-field Poly<Fp> operations rejected; nz_derive on ZMod(6) rejects zero divisors.
    let f5 = Field::new(5, 8).unwrap();
    let f7 = Field::new(7, 8).unwrap();
    match Poly::<Fp>::var(&f5, 0).unwrap().add(&Poly::<Fp>::var(&f7, 1).unwrap()) {
        Err(e) => assert_eq!(e.code, ErrorCode::WidthMismatch),
        Ok(_) => panic!("cross-field Poly::add must fail"),
    }
    let p_two = Poly::constant(Rat::from_int(2));
    let p_five = Poly::constant(Rat::from_int(5));
    let p_x = Poly::var(&(), 0).unwrap();
    let p_2x = p_x.scale(&Rat::from_int(2)).unwrap();
    assert_eq!(mpoly::nz_derive(&p_two, NzDomain::ZMod(6), &[], &[]).unwrap_err().code, ErrorCode::DivisionByZero);
    assert_eq!(mpoly::nz_derive(&p_2x, NzDomain::ZMod(6), &[p_x], &[]).unwrap_err().code, ErrorCode::DivisionByZero);
    assert!(mpoly::nz_derive(&p_five, NzDomain::ZMod(6), &[], &[]).is_ok());

    // Strict RFC 8259 JSON, Miller-Rabin, Grain::pow, growth caps, orders, estreg.
    assert!(parse_json_strict(r#"{"a":1,"a":2}"#).is_err());
    assert!(parse_json_strict(r#""\uD800""#).is_err());
    assert_eq!(parse_json_strict(r#""\uD83D\uDE00""#).unwrap().as_str(), Some("\u{1F600}"));
    assert!(is_prime(u64::MAX - 58));
    assert!(!is_prime(341_550_071_728_321));
    assert!(px().pow(i32::MIN).is_ok());
    assert_eq!(px().pow(2).unwrap().pow(i32::MIN).unwrap_err().code, ErrorCode::Overflow);
    assert_eq!(Grain::unit("bad grain").unwrap_err().code, ErrorCode::NotCanonical);
    assert_eq!(GrowState::from_pasts(vec![1]).order().unwrap_err().code, ErrorCode::NotCanonical);
    assert_eq!(growth::measure(&Dynamics::Percolation(Rat::ratio(1, 2).unwrap()), 9).unwrap_err().code, ErrorCode::Overflow);
    assert_eq!(orders::max_antichains(&Order::order(Rel::empty(0)).unwrap()).unwrap(), vec![Vec::<usize>::new()]);
    let b = estreg::lookup("bernoulli").unwrap().bound_for_n(&[Rat::ratio(1, 2).unwrap()], 10).unwrap();
    assert!(Est::new(Rat::ratio(1, 2).unwrap(), 10, b, "mm").is_ok());
    let _ = (Form::new, Grow { cap: 2, inv: GrowInvariants::default(), start: GrowState::empty() }, GrowInput::Stem(vec![]));
}

#[test]
fn review_v051_library_semantics_r01_r02_r03_r04_r06_r08_r10() {
    use granum_kernel::kernel::bigint::BigInt;
    use granum_kernel::kernel::process::Process;
    use granum_kernel::library::estcmp::{self, Span};
    use granum_kernel::library::field::ExactField;

    // R01: RatFn::eq_exact propagates Overflow instead of returning false, and
    // structural reflexivity holds for H / (H*x + 1) with H = 10^180.
    let h = BigInt::from_decimal(&format!("1{}", "0".repeat(180))).unwrap();
    let h_rat = Rat::from_bigint(h);
    let p_h = Poly::constant(h_rat);
    let p_hx1 = Poly::var(&(), 0).unwrap().scale(&h_rat).unwrap().add(&Poly::constant(Rat::ONE)).unwrap();
    let f = RatFn::ratio(p_h, p_hx1).unwrap();
    assert!(f.eq_exact(&f).unwrap());
    // Distinct non-identical fractions whose cross-product overflows must return Err(Overflow), never Ok(false).
    let p_2h = Poly::constant(h_rat.add(h_rat).unwrap());
    let p_2hx2 = Poly::var(&(), 0)
        .unwrap()
        .scale(&h_rat.add(h_rat).unwrap())
        .unwrap()
        .add(&Poly::constant(Rat::from_int(2)))
        .unwrap();
    let g = RatFn::ratio(p_2h, p_2hx2).unwrap();
    assert_eq!(f.eq_exact(&g).unwrap_err().code, ErrorCode::Overflow);

    // R02 / R11: GrowState::previous() preserves full predecessor counters and prior prefix.
    let s3 = GrowState::from_pasts(vec![0, 1, 3]);
    let s2 = s3.previous();
    let g_inv = Grow {
        cap: 5,
        inv: GrowInvariants { order: true, new_maximal: true, old_unchanged: true, natural: true, w: true },
        start: GrowState::empty(),
    };
    assert_eq!(s2.pasts, vec![0, 1]);
    assert_eq!(s2.ea, 1);
    assert_eq!(s2.eb, 0);
    assert_eq!(s2.prev_pasts(), &[0]);
    assert!(g_inv.invariant(&s2));

    // R03 / R04: Dynamics rejects invalid probabilities (p = 2) and negative CSG couplings.
    assert_eq!(
        growth::measure(&Dynamics::Percolation(Rat::from_int(2)), 2).unwrap_err().code,
        ErrorCode::NotInGrain
    );
    assert_eq!(
        growth::measure(&Dynamics::Csg(vec![Rat::ONE, Rat::from_int(-2)]), 2).unwrap_err().code,
        ErrorCode::NotInGrain
    );

    // R06: dimensionless unitless scaling & pow(1) preserve Kind (cannot bypass KindMismatch).
    let path_p0 = Pt::new(SiteId(0), vec![Z::new(0, 8, px()).unwrap()]).unwrap();
    let path_p1 = Pt::new(SiteId(0), vec![Z::new(2, 8, px()).unwrap()]).unwrap();
    let axis = granum_kernel::kernel::measure::axis(0, &path_p0, &path_p1).unwrap();
    let path_v = granum_kernel::kernel::measure::path(&path_p0, &path_p1).unwrap();
    let one = Z::lit(1).unwrap();
    assert_eq!(axis.mul(&one).unwrap().add(&path_v.mul(&one).unwrap()).unwrap_err().code, ErrorCode::KindMismatch);
    assert_eq!(axis.pow(1).unwrap().add(&path_v.pow(1).unwrap()).unwrap_err().code, ErrorCode::KindMismatch);

    // R08: bounded_live returns Overflow (exhausted cap) on Emit::Widen, not LivenessFails.
    let g1 = Grow { cap: 1, inv: GrowInvariants::default(), start: GrowState::empty() };
    let w_err = bounded_live(
        &g1,
        Some(3),
        &[GrowInput::Stem(vec![]), GrowInput::Stem(vec![]), GrowInput::Stem(vec![])],
        |s, _| s.k() == 2,
    )
    .unwrap_err();
    assert_eq!(w_err.code, ErrorCode::Overflow);

    // R10 / N01: exact-point Span comparison never overflows on 0 < 10^90.
    let big90 = Rat::from_bigint(BigInt::from_decimal(&format!("1{}", "0".repeat(90))).unwrap());
    assert_eq!(estcmp::lt(&Span::exact(Rat::ZERO), &Span::exact(big90)).unwrap(), granum_kernel::Tri::True);
}
