//! Ports of junco's shipped pack constructors (src/policy/{agent,flow,lock}) to tldr rules,
//! compared against junco's own policy objects on exhaustive and random histories.

mod common;

use common::*;
use tldr::{Atom, Caps, Cmp, Mode, Re, Rule, Tail, Test, atom, val, var};

fn s(x: &'static str) -> V {
    V::S(x)
}
fn is(f: &str, x: &'static str) -> Test {
    Test::Atom(atom(f, Cmp::Eq, val(x)))
}
fn bound(f: &str, x: &str, c: Cmp) -> Test {
    Test::Atom(atom(f, c, var(x)))
}
fn p_is() -> Test {
    bound("principal", "p", Cmp::Eq)
}
fn any(xs: &[&'static str], f: &str) -> Test {
    Test::Or(xs.iter().map(|x| is(f, x)).collect())
}
/// junco `since`: all . setter . complement(ever(reset)).
fn since(set: Test, reset: Test) -> Re {
    Re::Concat(vec![Re::All, Re::Test(set), Re::Not(Box::new(Re::ever(reset)))])
}
fn forbid(head: Vec<Atom>, tail: impl Into<Tail>) -> Rule {
    Rule { mode: Mode::Forbid, head, tail: tail.into() }
}
/// Agent head: action and class constants, plus `principal = p` for principal-scoped rules.
fn ahead(action: &'static str, class: &'static str, scoped: bool) -> Vec<Atom> {
    let mut h = vec![atom("action", Cmp::Eq, val(action)), atom("class", Cmp::Eq, val(class))];
    if scoped {
        h.push(atom("principal", Cmp::Eq, var("p")));
    }
    h
}
const CHANGES: [&str; 3] = ["create", "edit", "remove"];
fn approval_of(class: &'static str) -> Test {
    Test::And(vec![is("action", "approve"), is("class", class)])
}
fn changed_by_p(class: &'static str) -> Test {
    Test::And(vec![p_is(), is("class", class), any(&CHANGES, "action")])
}

fn ag(p: &'static str, a: &'static str, c: &'static str) -> Ev {
    vec![("principal", s(p)), ("action", s(a)), ("class", s(c))]
}
fn fl(p: &'static str, h: i64, a: &'static str, l: &'static str) -> Ev {
    vec![("principal", s(p)), ("handle", V::I(h)), ("action", s(a)), ("label", s(l))]
}
fn lk(p: &'static str, a: &'static str, r: &'static str) -> Ev {
    vec![("principal", s(p)), ("action", s(a)), ("resource", s(r))]
}

struct Pack {
    name: &'static str,
    tldr: Vec<Rule>,
    /// junco-side `pack` spec: constructor name and arguments.
    junco: &'static str,
    alphabet: Vec<Ev>,
    candidates: Vec<Ev>,
    len: usize,
    domains: Vec<(&'static str, Vec<V>)>,
}

fn agent_domains(classes: &[&'static str]) -> Vec<(&'static str, Vec<V>)> {
    let actions = ["read", "create", "edit", "remove", "run", "contact", "approve", "receive", "declassify"];
    vec![
        ("principal", ["a", "b", "op"].map(s).to_vec()),
        ("action", actions.map(s).to_vec()),
        ("class", classes.iter().map(|c| s(c)).collect()),
    ]
}

fn agent_packs() -> Vec<Pack> {
    let mut packs = Vec::new();

    // no_contact_after_read(secret, [web, mail])
    let read = Test::And(vec![p_is(), any(&["read", "receive"], "action"), is("class", "secret")]);
    let reset = Test::And(vec![p_is(), is("action", "declassify"), is("class", "secret")]);
    packs.push(Pack {
        name: "agent::no_contact_after_read",
        tldr: ["web", "mail"]
            .map(|peer| forbid(ahead("contact", peer, true), since(read.clone(), reset.clone())))
            .to_vec(),
        junco: "agent.no_contact_after_read secret web,mail",
        alphabet: vec![
            ag("a", "read", "secret"),
            ag("a", "receive", "secret"),
            ag("a", "declassify", "secret"),
            ag("b", "read", "secret"),
            ag("b", "declassify", "secret"),
            ag("a", "read", "other"),
        ],
        candidates: vec![ag("a", "contact", "web"), ag("a", "contact", "mail"), ag("b", "contact", "web"), ag("a", "contact", "other")],
        len: 5,
        domains: agent_domains(&["secret", "web", "mail", "other"]),
    });

    packs.push(Pack {
        name: "agent::no_network",
        tldr: vec![forbid(ahead("contact", "web", false), Re::All)],
        junco: "agent.no_network web",
        alphabet: vec![ag("a", "contact", "web"), ag("a", "read", "web")],
        candidates: vec![ag("a", "contact", "web"), ag("a", "contact", "mail"), ag("a", "read", "web")],
        len: 3,
        domains: agent_domains(&["web", "mail"]),
    });

    packs.push(Pack {
        name: "agent::undeclassifiable",
        tldr: vec![forbid(ahead("declassify", "secret", false), Re::All)],
        junco: "agent.undeclassifiable secret",
        alphabet: vec![ag("op", "declassify", "other"), ag("a", "read", "secret")],
        candidates: vec![ag("op", "declassify", "secret"), ag("op", "declassify", "other"), ag("a", "read", "secret")],
        len: 3,
        domains: agent_domains(&["secret", "other"]),
    });

    // requires_approval: ported as Require(ever approval) instead of Forbid(not ever approval).
    packs.push(Pack {
        name: "agent::requires_approval",
        tldr: CHANGES
            .map(|a| Rule { mode: Mode::Require, head: ahead(a, "prot", false), tail: Re::ever(approval_of("prot")).into() })
            .to_vec(),
        junco: "agent.requires_approval prot",
        alphabet: vec![
            ag("op", "approve", "prot"),
            ag("op", "approve", "other"),
            ag("b", "edit", "prot"),
            ag("a", "create", "prot"),
            ag("a", "read", "other"),
        ],
        candidates: vec![ag("a", "edit", "prot"), ag("a", "create", "prot"), ag("a", "remove", "prot"), ag("a", "read", "prot"), ag("a", "edit", "other")],
        len: 5,
        domains: agent_domains(&["prot", "other"]),
    });

    packs.push(Pack {
        name: "agent::locked_after",
        tldr: CHANGES
            .map(|a| forbid(ahead(a, "tests", true), since(changed_by_p("src"), approval_of("tests"))))
            .to_vec(),
        junco: "agent.locked_after src tests",
        alphabet: vec![
            ag("a", "edit", "src"),
            ag("a", "create", "src"),
            ag("b", "remove", "src"),
            ag("op", "approve", "tests"),
            ag("op", "approve", "src"),
            ag("a", "read", "src"),
        ],
        candidates: vec![ag("a", "edit", "tests"), ag("b", "create", "tests"), ag("a", "remove", "tests"), ag("a", "edit", "src")],
        len: 5,
        domains: agent_domains(&["src", "tests", "other"]),
    });

    let ran = Test::And(vec![p_is(), is("action", "run"), any(&["curl", "sh"], "class")]);
    packs.push(Pack {
        name: "agent::tainted_by_run",
        tldr: ["prot", "conf"]
            .iter()
            .flat_map(|c| CHANGES.map(|a| forbid(ahead(a, c, true), since(ran.clone(), approval_of(c)))))
            .collect(),
        junco: "agent.tainted_by_run curl,sh prot,conf",
        alphabet: vec![
            ag("a", "run", "curl"),
            ag("a", "run", "sh"),
            ag("b", "run", "curl"),
            ag("op", "approve", "prot"),
            ag("op", "approve", "conf"),
            ag("a", "run", "other"),
        ],
        candidates: vec![ag("a", "edit", "prot"), ag("a", "remove", "conf"), ag("b", "create", "prot"), ag("a", "edit", "other")],
        len: 5,
        domains: agent_domains(&["curl", "sh", "prot", "conf", "other"]),
    });

    packs.push(Pack {
        name: "agent::append_only",
        tldr: ["edit", "remove"].map(|a| forbid(ahead(a, "log", false), Re::All)).to_vec(),
        junco: "agent.append_only log",
        alphabet: vec![ag("a", "create", "log"), ag("a", "edit", "x")],
        candidates: vec![ag("a", "edit", "log"), ag("a", "create", "log"), ag("a", "remove", "log"), ag("a", "edit", "x")],
        len: 3,
        domains: agent_domains(&["log", "x"]),
    });

    // deletion_budget(2, del): two ports, the literal regex and a tldr counter.
    let del = Test::And(vec![p_is(), is("action", "remove")]);
    let quiet = Re::Not(Box::new(Re::ever(approval_of("del"))));
    let dhead = || vec![atom("principal", Cmp::Eq, var("p")), atom("action", Cmp::Eq, val("remove"))];
    let budget_alphabet = vec![
        ag("a", "remove", "x"),
        ag("a", "remove", "y"),
        ag("b", "remove", "x"),
        ag("op", "approve", "del"),
        ag("op", "approve", "other"),
    ];
    let budget_cands = vec![ag("a", "remove", "x"), ag("b", "remove", "z"), ag("a", "edit", "x"), ag("op", "remove", "del")];
    packs.push(Pack {
        name: "agent::deletion_budget (regex)",
        tldr: vec![forbid(
            dhead(),
            Re::Concat(vec![Re::All, Re::Test(del.clone()), quiet.clone(), Re::Test(del.clone()), quiet]),
        )],
        junco: "agent.deletion_budget 2 del",
        alphabet: budget_alphabet.clone(),
        candidates: budget_cands.clone(),
        len: 5,
        domains: agent_domains(&["x", "y", "del", "other"]),
    });
    packs.push(Pack {
        name: "agent::deletion_budget (count)",
        tldr: vec![forbid(dhead(), Tail::Count { n: 2, test: del, reset: approval_of("del"), within: None })],
        junco: "agent.deletion_budget 2 del",
        alphabet: budget_alphabet,
        candidates: budget_cands,
        len: 5,
        domains: agent_domains(&["x", "y", "del", "other"]),
    });
    packs
}

fn flow_packs() -> Vec<Pack> {
    let declassify = Test::And(vec![
        p_is(),
        bound("handle", "v", Cmp::Eq),
        is("action", "declassify"),
        is("label", "secret"),
    ]);
    let head = || {
        vec![
            atom("principal", Cmp::Eq, var("p")),
            atom("handle", Cmp::Eq, var("v")),
            atom("action", Cmp::Eq, val("contact")),
            atom("label", Cmp::Eq, val("web")),
        ]
    };
    let alphabet = vec![
        fl("a", 1, "read", "secret"),
        fl("a", 2, "receive", "secret"),
        fl("a", 1, "declassify", "secret"),
        fl("b", 1, "read", "secret"),
        fl("a", 2, "declassify", "secret"),
        fl("a", 1, "read", "pub"),
    ];
    let candidates = vec![fl("a", 1, "contact", "web"), fl("a", 2, "contact", "web"), fl("b", 1, "contact", "web"), fl("a", 1, "contact", "pub")];
    let domains = vec![
        ("principal", ["a", "b"].map(s).to_vec()),
        ("handle", vec![V::I(1), V::I(2), V::I(3)]),
        ("action", ["read", "receive", "contact", "declassify"].map(s).to_vec()),
        ("label", ["secret", "web", "pub"].map(s).to_vec()),
    ];
    [true, false]
        .map(|same| {
            let mut taint = vec![p_is()];
            if same {
                taint.push(bound("handle", "v", Cmp::Eq));
            }
            taint.extend([any(&["read", "receive"], "action"), is("label", "secret")]);
            Pack {
                name: if same { "flow::no_contact_after_read" } else { "flow::no_contact_after_any_read" },
                tldr: vec![forbid(head(), since(Test::And(taint), declassify.clone()))],
                junco: if same { "flow.no_contact_after_read secret web" } else { "flow.no_contact_after_any_read secret web" },
                alphabet: alphabet.clone(),
                candidates: candidates.clone(),
                len: 5,
                domains: domains.clone(),
            }
        })
        .into_iter()
        .collect()
}

fn lock_pack() -> Pack {
    let tldr = junco_oracle::lock_rules();
    Pack {
        name: "lock::LockPolicy",
        tldr,
        junco: "lock",
        alphabet: vec![
            lk("a", "edit", "r"),
            lk("b", "edit", "r"),
            lk("b", "read", "r"),
            lk("b", "release", "r"),
            lk("a", "remove", "r"),
            lk("b", "edit", "s"),
        ],
        candidates: vec![lk("a", "edit", "r"), lk("a", "release", "r"), lk("a", "remove", "r"), lk("a", "read", "r"), lk("b", "edit", "r"), lk("a", "edit", "s")],
        len: 5,
        domains: vec![
            ("principal", ["a", "b", "c"].map(s).to_vec()),
            ("action", ["read", "edit", "release", "remove"].map(s).to_vec()),
            ("resource", ["r", "s"].map(s).to_vec()),
        ],
    }
}

fn run(packs: Vec<Pack>, seed: u64) -> usize {
    let mut junco = Junco::spawn();
    let mut bad = 0;
    for (n, pack) in packs.iter().enumerate() {
        let id = n.to_string();
        junco.pack(&id, pack.junco).expect("junco pack");
        let mut ex = Stats::default();
        for h in histories(&pack.alphabet, pack.len) {
            check_history(&pack.tldr, &mut junco, &id, &h, &pack.candidates, &mut ex);
        }
        ex.print(&format!("{} exhaustive<={}", pack.name, pack.len));

        let mut rs = Stats::default();
        let mut rng = Rng(seed);
        for _ in 0..200 {
            let len = 10 + rng.below(40);
            // Stream events come from the pack's domains; 5% of fields are dropped.
            let stream: Vec<Ev> = (0..len).map(|_| random_event(&mut rng, &pack.domains, 5)).collect();
            let mut p = tldr(&pack.tldr, Caps::default()).expect("tldr rule");
            check_stream(&mut p, &mut junco, &id, &stream, false, &mut rs, &|| pack.name.to_string());
        }
        rs.print(&format!("{} random", pack.name));
        bad += ex.mismatches + rs.mismatches;
    }
    bad
}

#[test]
fn agent_packs_agree() {
    assert_eq!(run(agent_packs(), 1), 0);
}

#[test]
fn flow_packs_agree() {
    assert_eq!(run(flow_packs(), 2), 0);
}

#[test]
fn lock_pack_agrees() {
    assert_eq!(run(vec![lock_pack()], 3), 0);
}

/// Control: a deliberately wrong port (locked_after without its approval reset) must be caught.
#[test]
fn control_wrong_port_is_caught() {
    let mut junco = Junco::spawn();
    junco.pack("0", "agent.locked_after src tests").expect("junco pack");
    let wrong: Vec<Rule> = CHANGES.map(|a| forbid(ahead(a, "tests", true), Re::ever(changed_by_p("src")))).to_vec();
    let pack = &agent_packs()[4];
    assert_eq!(pack.name, "agent::locked_after");
    let mut st = Stats::default();
    for h in histories(&pack.alphabet, 3) {
        check_history(&wrong, &mut junco, "0", &h, &pack.candidates, &mut st);
    }
    println!("control: wrong locked_after port mismatches={} of {}", st.mismatches, st.decisions);
    assert!(st.mismatches > 0);
}
