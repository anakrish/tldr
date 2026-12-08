//! Stack use at maximum depth: every shape, at the deepest form that loads, must run loading,
//! commits and decisions within `Caps::depth` × 512 bytes (the documented budget). Measured
//! need: under 384 KiB for ~1020 levels.
#![allow(clippy::unwrap_used, clippy::indexing_slicing, clippy::std_instead_of_core, clippy::std_instead_of_alloc, clippy::arithmetic_side_effects, clippy::as_conversions, clippy::cast_possible_truncation)]
use tldr::*;
fn t(v: u64) -> Re { Re::Test(Test::Atom(atom("n", Cmp::Eq, val(v)))) }
fn shapes(d: usize) -> Vec<(&'static str, Re)> {
    let b = |r: Re| Box::new(r);
    vec![
        ("star-not", (0..d).fold(t(0), |e, k| if k % 2 == 0 { Re::Star(b(e)) } else { Re::Not(b(e)) })),
        ("star-cat", (0..d / 2).fold(t(0), |e, k| Re::Star(b(Re::Concat(vec![t(k as u64 % 3), e]))))),
        ("cat-star", (0..d / 2).fold(t(0), |e, k| Re::Concat(vec![Re::Star(b(e)), t(k as u64 % 3)]))),
        ("not-cat-all", (0..d / 2).fold(t(0), |e, _| Re::Not(b(Re::Concat(vec![Re::All, e]))))),
        ("inter-union", (0..d / 2).fold(t(0), |e, k| if k % 2 == 0 { Re::Inter(vec![Re::Star(b(e)), Re::All]) } else { Re::Union(vec![e, t(1)]) })),
        ("flat-cat", Re::Concat((0..d - 2).map(|k| Re::Star(b(t(k as u64 % 3)))).collect())),
    ]
}
#[test]
fn max_depth_fits_half_a_megabyte() {
    let d = Caps::default().depth;
    for i in 0..shapes(4).len() {
        // The deepest form of this shape that loads.
        let ok = |k: usize| Policy::default().rule(&Rule { mode: Mode::Forbid, head: vec![], tail: shapes(k).swap_remove(i).1.into() }).is_ok();
        let (mut lo, mut hi) = (4, 4 * d);
        while lo + 1 < hi { let m = (lo + hi) / 2; if ok(m) { lo = m } else { hi = m } }
        let (name, r) = shapes(lo).swap_remove(i);
        assert!(lo * 2 > d, "{name}: only {lo} deep loads");
        let h = std::thread::Builder::new().stack_size(d * 512).spawn(move || {
            let mut p = Policy::default();
            let r = p.rule(&Rule { mode: Mode::Forbid, head: vec![], tail: r.into() });
            let (mut ok, mut no) = (0, 0);
            if r.is_ok() {
                for i in 0..300u64 {
                    let e = Event { ts: i, seq: i, rec: Value::from_json_str(&format!(r#"{{"n":{}}}"#, (i * 7 + i / 5) % 4)).unwrap() };
                    let _ = p.decide(&e);
                    if p.commit(&e).is_ok() { ok += 1 } else { no += 1 }
                }
            }
            (r, ok, no)
        });
        let (r, ok, no) = h.unwrap().join().unwrap();
        assert!(r.is_ok() && ok + no == 300, "{name}: {r:?}");
    }
}
