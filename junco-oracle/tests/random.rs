//! Random rules (Union/Inter/Not/Star, Eq/Ne, constants and head variables) translated to junco,
//! decided on random streams.
//!
//! Generators stay inside the shared conventions (see `common`): every field has one type
//! (f0, f1 strings; f2 int), head atoms are `Eq` on distinct fields with distinct variables, and
//! a variable is only compared against the field it binds (junco scoping).

mod common;

use common::*;
use tldr::{Caps, Cmp, Mode, Re, Rule, Tail, Test, atom, val, var};

fn domains() -> Vec<(&'static str, Vec<V>)> {
    vec![
        ("f0", vec![V::S("a"), V::S("b"), V::S("c")]),
        ("f1", vec![V::S("a"), V::S("b")]),
        ("f2", vec![V::I(0), V::I(1), V::I(2)]),
    ]
}
const FIELDS: [&str; 3] = ["f0", "f1", "f2"];

/// Head variables in scope: (variable name, field it binds).
type Bound = Vec<(String, usize)>;

fn gen_atom(rng: &mut Rng, bound: &Bound) -> Test {
    let f = rng.below(3);
    let cmp = if rng.chance(1, 2) { Cmp::Eq } else { Cmp::Ne };
    // junco scopes a head variable to its own field ("resolves a tail name only in its own
    // coordinate", junco-core scope.rs); a cross-field use is a compile error there.
    let own: Vec<&(String, usize)> = bound.iter().filter(|(_, g)| *g == f).collect();
    let op = if !own.is_empty() && rng.chance(2, 3) {
        var(&rng.pick(&own).0)
    } else {
        match rng.pick(&domains()[f].1) {
            V::S(s) => val(*s),
            V::I(i) => val(*i),
        }
    };
    Test::Atom(atom(FIELDS[f], cmp, op))
}

fn gen_test(rng: &mut Rng, depth: usize, bound: &Bound) -> Test {
    match rng.below(if depth == 0 { 8 } else { 11 }) {
        0 => Test::True,
        1 => Test::False,
        2..=7 => gen_atom(rng, bound),
        8 | 9 => {
            let ts = (0..2 + rng.below(2)).map(|_| gen_test(rng, depth - 1, bound)).collect();
            if rng.chance(1, 2) { Test::And(ts) } else { Test::Or(ts) }
        }
        _ => gen_atom(rng, bound),
    }
}

fn gen_re(rng: &mut Rng, depth: usize, bound: &Bound) -> Re {
    let k = if depth == 0 { rng.below(10) } else { rng.below(18) };
    let kids = |rng: &mut Rng, n: usize| (0..n).map(|_| gen_re(rng, depth - 1, bound)).collect::<Vec<_>>();
    match k {
        0 => Re::Empty,
        1 => Re::All,
        2 => Re::Eps,
        3..=9 => Re::Test(gen_test(rng, 1, bound)),
        10 | 11 => Re::Union(kids(rng, 2)),
        12 | 13 => {
            let n = 2 + rng.below(2);
            Re::Concat(kids(rng, n))
        }
        14 => Re::Star(Box::new(gen_re(rng, depth - 1, bound))),
        15 => Re::Inter(kids(rng, 2)),
        16 => Re::Not(Box::new(gen_re(rng, depth - 1, bound))),
        _ => Re::ever(gen_test(rng, 1, bound)),
    }
}

fn gen_rule(rng: &mut Rng) -> Rule {
    let mut head = Vec::new();
    let mut bound: Bound = Vec::new();
    for f in 0..3 {
        if rng.chance(2, 5) {
            if rng.chance(1, 2) {
                let x = format!("x{f}");
                head.push(atom(FIELDS[f], Cmp::Eq, var(&x)));
                bound.push((x, f));
            } else {
                head.push(const_atom(rng, f));
            }
        }
    }
    let depth = 1 + rng.below(4);
    let tail = if rng.chance(1, 10) {
        let a = Tail::Re(gen_re(rng, depth, &bound));
        let b = Tail::Re(gen_re(rng, depth, &bound));
        match rng.below(3) {
            0 => Tail::And(vec![a, b]),
            1 => Tail::Or(vec![a, b]),
            _ => Tail::Not(Box::new(a)),
        }
    } else {
        Tail::Re(gen_re(rng, depth, &bound))
    };
    let mode = if rng.chance(1, 2) { Mode::Forbid } else { Mode::Require };
    Rule { mode, head, tail }
}

/// A constant head atom on field `f`.
fn const_atom(rng: &mut Rng, f: usize) -> tldr::Atom {
    match rng.pick(&domains()[f].1) {
        V::S(s) => atom(FIELDS[f], Cmp::Eq, val(*s)),
        V::I(i) => atom(FIELDS[f], Cmp::Eq, val(*i)),
    }
}

fn run(seed: u64, rules: usize, caps: Caps, small: bool, label: &str) -> Stats {
    let mut rng = Rng(seed);
    let mut junco = Junco::spawn();
    let mut total = Stats::default();
    let (mut tldr_refused, mut junco_refused, mut cut) = (0, 0, 0);
    let mut shown = 0;
    for n in 0..rules {
        let rule = gen_rule(&mut rng);
        let id = n.to_string();
        if let Err(e) = tldr(std::slice::from_ref(&rule), caps) {
            if tldr_refused == 0 {
                println!("  tldr refused ({e:?}) a rule of {} bytes", format!("{rule:?}").len());
            }
            tldr_refused += 1;
            continue;
        }
        if let Err(e) = junco.rule(&id, &rule) {
            junco_refused += 1;
            if shown < 3 {
                shown += 1;
                println!("  junco refused rule {rule:?}: {e}");
            }
            continue;
        }
        for _ in 0..3 {
            let len = 5 + rng.below(36);
            let stream: Vec<Ev> = (0..len).map(|_| random_event(&mut rng, &domains(), 8)).collect();
            let mut p = tldr(std::slice::from_ref(&rule), caps).expect("tldr rule");
            let mut st = Stats::default();
            if !check_stream(&mut p, &mut junco, &id, &stream, small, &mut st, &|| format!("rule={rule:?}")) {
                cut += 1;
            }
            total.add(&st);
            if total.repros.len() < 3 {
                total.repros.extend(st.repros);
            }
        }
    }
    total.print(label);
    println!("  rules={rules} tldr_refused={tldr_refused} junco_refused={junco_refused} streams_cut_by_keycap={cut}");
    total
}

#[test]
fn random_rules_agree() {
    let s = run(7, 6000, Caps::default(), false, "random rules (default caps)");
    assert_eq!(s.mismatches, 0);
    assert!(s.denials > 1000, "oracle not engaged");
}

#[test]
fn random_rules_small_caps() {
    let caps = Caps { keys: 3, ..Caps::default() };
    let s = run(11, 1500, caps, true, "random rules (keys=3)");
    assert_eq!(s.mismatches, 0);
}
