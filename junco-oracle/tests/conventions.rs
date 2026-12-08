//! Pins the junco conventions the generators rely on, and the places tldr differs.
//! Each case runs in a fresh junco process (a junco Store fixes field types on first use).

mod common;

use common::*;
use tldr::{Caps, Cmp, Mode, Re, Rule, Test, Verdict, atom, val, var};

fn ev(fields: &[(&'static str, V)]) -> Ev {
    fields.to_vec()
}

/// (tldr verdict, junco verdict) for one rule, history and candidate.
fn both(rule: &Rule, history: &[Ev], cand: &Ev) -> (Verdict, JV) {
    let mut p = tldr(std::slice::from_ref(rule), Caps::default()).expect("tldr rule");
    for (i, e) in history.iter().enumerate() {
        p.commit(&event(e, i as u64 + 1)).expect("commit");
    }
    let c = event(cand, history.len() as u64 + 1);
    let mut j = Junco::spawn();
    j.rule("0", rule).expect("junco rule");
    j.hist(history).expect("junco history");
    (p.decide(&c).expect("decide"), j.ask("0", &[c]).remove(0))
}

fn deny(v: Verdict) -> bool {
    matches!(v, Verdict::Deny(..))
}

#[test]
fn shared_conventions_agree() {
    let s = |x| V::S(x);
    // A missing field makes both Eq and Ne false (no event of the history has f1).
    let r = Rule {
        mode: Mode::Forbid,
        head: vec![],
        tail: Re::ever(Test::Or(vec![
            Test::Atom(atom("f1", Cmp::Eq, val("a"))),
            Test::Atom(atom("f1", Cmp::Ne, val("a"))),
        ]))
        .into(),
    };
    let (t, j) = both(&r, &[ev(&[("f0", s("a"))])], &ev(&[("f0", s("a"))]));
    assert_eq!((t, j), (Verdict::Allow, JV::Allow));

    // A candidate lacking a head field does not fire the rule, even with tail All.
    let r = Rule { mode: Mode::Forbid, head: vec![atom("f0", Cmp::Eq, val("a"))], tail: Re::All.into() };
    let (t, j) = both(&r, &[], &ev(&[("f1", s("a"))]));
    assert_eq!((t, j), (Verdict::Allow, JV::Allow));

    // Require: deny when the committed history is outside the tail (candidate excluded).
    let r = Rule { mode: Mode::Require, head: vec![], tail: Re::ever(Test::Atom(atom("f0", Cmp::Eq, val("a")))).into() };
    let (t, j) = both(&r, &[], &ev(&[("f0", s("a"))]));
    assert!(deny(t) && j == JV::Deny);
}

#[test]
fn convention_differences() {
    let s = |x| V::S(x);
    // 1. Type mismatch: an int constant against a string field. tldr: Eq is false -> Allow.
    //    junco: compile/type error, which RulePolicy reports as a denial.
    let r = Rule { mode: Mode::Forbid, head: vec![], tail: Re::ever(Test::Atom(atom("f0", Cmp::Eq, val(1i64)))).into() };
    let (t, j) = both(&r, &[ev(&[("f0", s("a"))])], &ev(&[("f0", s("a"))]));
    println!("type mismatch:       tldr={t:?} junco={j:?}");
    assert!(t == Verdict::Allow && matches!(j, JV::Error(_)));

    // 2. Cross-field variable use: tldr compares f1 against the value bound from f0; junco
    //    scopes variables to their own field and refuses to compile (=> deny).
    let r = Rule {
        mode: Mode::Forbid,
        head: vec![atom("f0", Cmp::Eq, var("x"))],
        tail: Re::ever(Test::Atom(atom("f1", Cmp::Eq, var("x")))).into(),
    };
    let (t, j) = both(&r, &[ev(&[("f0", s("b")), ("f1", s("a"))])], &ev(&[("f0", s("a"))]));
    println!("cross-field var:     tldr={t:?} junco={j:?}");
    assert!(deny(t) && matches!(j, JV::Error(_)));

    // 3. One variable on two head fields: tldr binds on the first and checks equality on the
    //    second; junco rejects it (VariableFieldConflict => deny).
    let r = Rule {
        mode: Mode::Forbid,
        head: vec![atom("f0", Cmp::Eq, var("x")), atom("f1", Cmp::Eq, var("x"))],
        tail: Re::Eps.into(),
    };
    let (t, j) = both(&r, &[], &ev(&[("f0", s("a")), ("f1", s("b"))]));
    println!("var on two fields:   tldr={t:?} junco={j:?}");
    assert!(t == Verdict::Allow && matches!(j, JV::Error(_)));
}
