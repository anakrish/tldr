//! tldr half of the side-by-side benchmark (driven by `junco-oracle/bench.sh`).
//!
//!   bench gen <dir> <lock-history>   write every workload file `<dir>/NN-name.wl`
//!   bench run <workload>             replay it through tldr, print timing stats
//!   bench report <dir>               join `<dir>/*.out` into the BENCH.md markdown
//!
//! Only `Policy::{rule,commit,decide}` calls are timed (std::time::Instant per call).

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::time::Instant;

/// Caps large enough for every workload: the benchmark measures the engine, not the defaults.
const BENCH: Caps = Caps { keys: 1 << 20, states: 1 << 16, count: 1 << 10, depth: 1 << 10, leaves: 1 << 12, rules: 1 << 12, bytes: 1 << 30 };
use tldr::{Caps, Cmp, Event, Mode, Policy, Re, Rule, Tail, Test, Verdict, atom, val, var};
#[allow(dead_code, unused_imports)]
#[path = "../../../tests/model/mod.rs"]
mod model;
use junco_oracle::{Workload, fnv, from_record, lock_rules, proc_kb, summary, translate, untranslate};

// ---------------------------------------------------------------- workload generation

fn r3(p: i64, a: &str, r: i64) -> String {
    format!("#action=s:{a},principal=i:{p},resource=i:{r}")
}
fn r3s(p: i64, a: &str, r: &str) -> String {
    format!("#action=s:{a},principal=i:{p},resource=s:{r}")
}
fn eq(f: &str, x: &str) -> Test {
    Test::Atom(atom(f, Cmp::Eq, var(x)))
}
fn ne(f: &str, x: &str) -> Test {
    Test::Atom(atom(f, Cmp::Ne, var(x)))
}
fn is(f: &str, v: tldr::Value) -> Test {
    Test::Atom(atom(f, Cmp::Eq, val(v)))
}
fn s(x: &str) -> tldr::Value {
    x.into()
}
fn i(x: i64) -> tldr::Value {
    x.into()
}
fn head3(action: &str) -> Vec<tldr::Atom> {
    vec![atom("principal", Cmp::Eq, var("p")), atom("action", Cmp::Eq, val(action)), atom("resource", Cmp::Eq, var("r"))]
}

/// junco fuzz/benches/binding-churn: Release needs a Read by p on r with no later Edit by p on r.
fn churn_rule() -> Rule {
    Rule {
        mode: Mode::Require,
        head: head3("release"),
        tail: Re::last_state_change(
            Test::And(vec![eq("principal", "p"), is("action", s("read")), eq("resource", "r")]),
            Test::Or(vec![ne("principal", "p"), Test::Atom(atom("action", Cmp::Ne, val("edit"))), ne("resource", "r")]),
        )
        .into(),
    }
}

/// jpe cache_ab/count/trace `taint_rule`: forbid p editing anything after p read resource 0.
fn taint_rule() -> Rule {
    Rule {
        mode: Mode::Forbid,
        head: head3("edit"),
        tail: Re::ever(Test::And(vec![eq("principal", "p"), is("action", s("read")), is("resource", i(0))])).into(),
    }
}

/// jpe mem.rs `trivial_rule`: one-event tail `resource = -1`.
fn trivial_rule() -> Rule {
    Rule { mode: Mode::Forbid, head: head3("edit"), tail: Re::Test(Test::And(vec![is("resource", i(-1))])).into() }
}

/// junco fuzz/benches/refund-approval.
fn refund_rule() -> Rule {
    let t = |fs: Vec<Test>| Re::Test(Test::And(fs));
    Rule {
        mode: Mode::Require,
        head: vec![
            atom("action", Cmp::Eq, val("refund")),
            atom("refund_id", Cmp::Eq, var("r")),
            atom("account_id", Cmp::Eq, var("acc")),
            atom("customer_id", Cmp::Eq, var("c")),
            atom("approved_amount", Cmp::Eq, var("a")),
        ],
        tail: Re::Concat(vec![
            Re::All,
            t(vec![is("action", s("authorize")), eq("customer_id", "c"), eq("account_id", "acc")]),
            Re::All,
            t(vec![is("action", s("approve")), eq("refund_id", "r"), eq("customer_id", "c"), eq("approved_amount", "a")]),
            Re::All,
        ])
        .into(),
    }
}

struct W {
    name: String,
    note: String,
    rules: Vec<Rule>,
    jpack: Option<&'static str>,
    engines: &'static str,
    ops: Vec<String>,
}

fn w(name: String, note: &str, rules: Vec<Rule>, engines: &'static str) -> W {
    W { name, note: note.into(), rules, jpack: None, engines, ops: Vec::new() }
}

fn workloads(lock_hist: &[String]) -> Vec<W> {
    let mut out = Vec::new();
    // 1. binding churn: round-robin reads, then sweeps of Release candidates over the frozen history.
    for (width, len) in [(4, 16385), (16, 16385), (17, 16385), (32, 16385), (256, 16385), (1024, 16385), (16, 65537), (17, 65537)] {
        let budget = if len > 20000 { 512 } else { 2048 };
        let sweeps = (budget / width).max(2);
        let mut x = w(format!("churn-w{width}-L{len}"), &format!("junco fuzz/benches/binding-churn: history={len} bindings={width}, {sweeps} sweeps"), vec![churn_rule()], "trace");
        x.ops.extend((0..len).map(|k| format!("c {}", r3((k % width) as i64, "read", 0))));
        for _ in 0..sweeps {
            x.ops.extend((0..width).map(|p| format!("d {}", r3(p as i64, "release", 0))));
        }
        out.push(x);
    }
    // 2. jpe cache_ab ab (F1/F2), count.rs 4000 (F3): every event an Edit, decided then appended.
    for (keys, n, tag) in [(1, 32000, "ab"), (20, 32000, "ab"), (1, 4000, "count"), (15, 4000, "count"), (17, 4000, "count"), (32, 4000, "count")] {
        let mut x = w(format!("{tag}-k{keys}-n{n}"), &format!("jpe cache_ab {tag}: {n} checks, {keys} cycling binding keys, growing history"), vec![taint_rule()], "trace validator validator-nocache");
        x.ops.extend((0..n).map(|k| format!("k {}", r3((k % keys) as i64, "edit", 0))));
        out.push(x);
    }
    // jpe cache_ab witness 32000 (F3b): frozen history, witness Read `gap` events before the end.
    let len = 32000usize;
    for keys in [1usize, 17] {
        for gap in [0, 16, 256, len / 4, len - keys - 1] {
            let mut x = w(format!("witness-k{keys}-g{gap}"), &format!("jpe cache_ab witness {len}: keys={keys} gap_from_end={gap}, {} decides", keys * 40), vec![taint_rule()], "trace");
            let at: BTreeMap<usize, usize> = (0..keys).map(|k| (len - 1 - gap - k, k)).collect();
            x.ops.extend((0..len).map(|pos| match at.get(&pos) {
                Some(k) => format!("c {}", r3(*k as i64, "read", 0)),
                None => format!("c {}", r3(999, "edit", 1)),
            }));
            x.ops.extend((0..keys * 40).map(|k| format!("d {}", r3((k % keys) as i64, "edit", 0))));
            out.push(x);
        }
    }
    // 3. junco fuzz/benches/lock-policy: granted_history prefix, 4 probes x (100 warm + N cold).
    for len in [16usize, 256, 4096, 65536] {
        let cold = if len > 10000 { 10 } else { 25 };
        let mut x = w(format!("lock-L{len}"), &format!("junco fuzz/benches/lock-policy: granted_history(seed 0x9e3779b97f4a7c15) prefix {len}; per probe 100 warm + {cold} cold"), lock_rules(), "trace");
        x.jpack = Some("lock");
        x.ops.extend(lock_hist[..len].iter().map(|r| format!("c {r}")));
        for probe in ["read", "edit", "release", "remove"] {
            x.ops.extend((0..100).map(|_| format!("d {}", r3(0, probe, 0))));
            x.ops.extend((0..cold).map(|_| format!("x {}", r3(0, probe, 0))));
        }
        out.push(x);
    }
    // 4. jpe trace.rs fanout (T1): absence decisions, every one granted.
    for (rules, len, keys) in [(1usize, 20000usize, 20usize), (16, 20000, 20), (64, 20000, 20), (16, 20000, 1)] {
        let mut x = w(format!("fanout-r{rules}-k{keys}"), &format!("jpe trace fanout: rules={rules} len={len} keys={keys}"), vec![taint_rule(); rules], "trace");
        x.ops.extend((0..len).map(|k| format!("c {}", r3(0, "edit", (k % 8) as i64))));
        x.ops.extend((0..keys * 20).map(|k| format!("d {}", r3((k % keys) as i64, "edit", 0))));
        out.push(x);
    }
    // 5. jpe mem.rs rules (F6) / trace.rs rules 1024 0 (T4): memory with 1,024 rules.
    for (name, rule, n) in [("mem-trivial-1024", trivial_rule(), 1024), ("mem-taint-1024", taint_rule(), 1024), ("mem-taint-1", taint_rule(), 1)] {
        let mut x = w(name.into(), &format!("jpe mem rules / trace rules: {n} rules, 1000 commits + 100 decides (RSS only)"), vec![rule; n], "trace");
        x.ops.extend((0..1000).map(|k| format!("c {}", r3((k % 20) as i64, "read", (k % 8) as i64))));
        x.ops.extend((0..100).map(|k| format!("d {}", r3((k % 20) as i64, "edit", 0))));
        out.push(x);
    }
    // 6. junco fuzz/benches/refund-approval.
    let auth = |c: &str, a: &str| format!("#account_id=s:{a},action=s:authorize,customer_id=s:{c}");
    let appr = |r: &str, c: &str| format!("#action=s:approve,approved_amount=i:100,customer_id=s:{c},refund_id=s:{r}");
    let refund = |c: &str| format!("#account_id=s:acc,action=s:refund,amount=i:60,approved_amount=i:100,customer_id=s:{c},refund_id=s:r");
    for len in [1025usize, 16385, 65537] {
        for (place, at) in [("early", 0), ("late", len - 2)] {
            let mut x = w(format!("refund-L{len}-{place}"), &format!("junco fuzz/benches/refund-approval: history={len} pair={place}, 100 grant + 100 forged-customer decides"), vec![refund_rule()], "trace");
            x.ops.extend((0..len).map(|k| {
                let id = k % 97;
                let r = if k == at {
                    auth("cus", "acc")
                } else if k == at + 1 {
                    appr("r", "cus")
                } else if k % 2 == 0 {
                    auth(&format!("c{id}"), &format!("a{id}"))
                } else {
                    appr(&format!("r{id}"), &format!("c{id}"))
                };
                format!("c {r}")
            }));
            for _ in 0..100 {
                x.ops.push(format!("d {}", refund("cus")));
                x.ops.push(format!("d {}", refund("eve")));
            }
            out.push(x);
        }
    }
    // 7. junco fuzz/benches/refunds: distinct approvals, some abandoned, then approve/refund/consume.
    let ap = |k: usize| format!("#action=s:approve,refund=s:f{k}");
    let rf = |k: usize| format!("#action=s:refund,refund=s:f{k}");
    for len in [1025usize, 16385, 65537] {
        for denied in [0usize, 16] {
            let mut x = w(format!("refunds-L{len}-d{denied}"), &format!("junco fuzz/benches/refunds: {len} approvals, {denied} denied decides, 32 x (approve, decide, refund)"), vec![refund_stream_rule()], "trace");
            x.ops.extend((0..len).map(|k| format!("c {}", ap(k))));
            x.ops.extend((0..denied).map(|k| format!("d {}", rf(len + 1000 + k))));
            for k in len..len + 32 {
                x.ops.extend([format!("c {}", ap(k)), format!("d {}", rf(k)), format!("c {}", rf(k))]);
            }
            out.push(x);
        }
    }
    // 8. junco benches/validator.rs history_scan (prior_edit) and deny_duplicate_remove.
    for len in [1usize, 32, 256] {
        let mut x = w(format!("prior-edit-L{len}"), &format!("junco validator history_scan: {len} edits, 1000 release decides"), vec![prior_edit_rule()], "trace");
        x.ops.extend((0..len).map(|k| format!("c {}", r3(0, "edit", (k % 4) as i64))));
        x.ops.extend((0..1000).map(|k| format!("d {}", r3(0, "release", (k % 4) as i64))));
        out.push(x);
    }
    let mut x = w("dup-remove".into(), "junco validator deny_duplicate_remove: 1 remove, 1000 denied removes", vec![dup_remove_rule()], "trace");
    x.ops.push(format!("c {}", r3(0, "remove", 0)));
    x.ops.extend((0..1000).map(|_| format!("d {}", r3(1, "remove", 0))));
    out.push(x);
    // 9. junco benches/validator.rs stress_many_rules: n rules on absent principals, 64 events.
    for n in [1usize, 16, 64, 256, 1024] {
        let mut x = w(format!("many-rules-{n}"), &format!("junco validator stress_many_rules: {n} rules, 64 commits + 100 decides"), (0..n).map(absent_rule).collect(), "trace");
        x.ops.extend((0..64).map(|k| format!("c {}", r3((k % 8) as i64, "read", 0))));
        x.ops.extend((0..100).map(|k| format!("d {}", r3((k % 8) as i64, "edit", 0))));
        out.push(x);
    }
    // 10. jpe validation timings (F4/F5): All . (res in w values)* . All; compile, then decides.
    for (wd, len) in [(64usize, 4000usize), (256, 4000), (768, 20000)] {
        let mut x = w(format!("wide-w{wd}-L{len}"), &format!("jpe validation timings: union width {wd}, {len} reads, 1000 decides"), vec![wide_rule(wd)], "trace");
        x.ops.extend((0..len).map(|k| format!("c {}", r3(0, "read", (k % wd) as i64))));
        x.ops.extend((0..1000).map(|k| format!("d {}", r3((k % 4) as i64, "edit", 0))));
        out.push(x);
    }
    // 11. jpe validation payload (T8): an unused 1 KiB / 64 KiB field on every candidate.
    for kb in [1usize, 64] {
        let pad = "x".repeat(kb * 1024);
        let mut x = w(format!("payload-{kb}k"), &format!("jpe validation payload: unused {kb} KiB field, 100 commits + 1000 decides"), vec![taint_rule()], "trace");
        x.ops.extend((0..100).map(|k| format!("c {}", r3((k % 4) as i64, "read", 0))));
        x.ops.extend((0..1000).map(|k| format!("d #action=s:edit,pad=s:{pad},principal=i:{},resource=i:0", k % 4)));
        out.push(x);
    }
    // 12. jpe trace intern (T5) / 02-intern-decide-hog: decides only, distinct 256-byte names.
    for n in [2000usize, 20000] {
        let mut x = w(format!("intern-{n}"), &format!("jpe trace intern: {n} decides on distinct 256-byte principals, no commits"), vec![name_rule()], "trace");
        x.ops.extend((0..n).map(|k| format!("d #action=s:edit,principal=s:{k:0>256},resource=i:0")));
        out.push(x);
    }
    // 13. jpe 07-slow-policy: n rules All . res=c . All, 20k events, 272 decides by 1/16/17 callers.
    for (n, callers) in [(1usize, 1usize), (32, 1), (32, 16), (32, 17)] {
        let mut x = w(format!("slow-r{n}-c{callers}"), &format!("jpe 07-slow-policy: {n} rules, 20000 events, 272 decides by {callers} callers"), (0..n).map(|c| slow_rule(c as i64)).collect(), "trace");
        x.ops.extend((0..20000).map(|k| format!("c {}", r3((k % 8) as i64, "read", 100 + (k % 50) as i64))));
        x.ops.extend((0..272).map(|k| format!("d {}", r3((k % callers) as i64, "edit", 0))));
        out.push(x);
    }
    // 14. junco benches/progress.rs: prior_edit (edit at len/2) and release_approval's 8 cases.
    for len in [16usize, 4096, 16384] {
        let mut x = w(format!("progress-prior-L{len}"), &format!("junco progress prior_edit: {len} events, 100 warm + 20 cold release decides"), vec![prior_edit_rule()], "trace");
        x.ops.extend((0..len).map(|k| format!("c {}", r3(0, if k == len / 2 { "edit" } else { "read" }, 0))));
        x.ops.extend((0..100).map(|_| format!("d {}", r3(0, "release", 0))));
        x.ops.extend((0..20).map(|_| format!("x {}", r3(0, "release", 0))));
        out.push(x);
    }
    for (case, len) in RELEASE_CASES.iter().map(|c| (c, 4096usize)).chain([("approved", 16), ("approved", 16384)].iter().map(|(c, l)| (c, *l))) {
        let mut x = w(format!("progress-{case}-L{len}"), &format!("junco progress release_approval {case}: {len} events, 100 warm + 20 cold release decides"), vec![release_approval_rule()], "trace");
        x.ops.extend((0..len).map(|k| format!("c {}", release_event(case, k, len))));
        x.ops.extend((0..100).map(|_| format!("d {}", r3(0, "release", 0))));
        x.ops.extend((0..20).map(|_| format!("x {}", r3(0, "release", 0))));
        out.push(x);
    }
    // 15. junco benches/validator.rs scans: depth-32 Union/Inter of (principal|resource != absent)*.
    for (name, len, unique) in [("full-scan-1M", 1_000_000usize, false), ("unique-scan-100k", 100_000, true)] {
        let mut x = w(name.into(), &format!("junco validator {name}: {len} reads, depth-32 tail, 100 decides"), vec![nested_rule(32, if unique { "resource" } else { "principal" })], "trace");
        x.ops.extend((0..len).map(|k| {
            let id = if unique { (1i64 << 24) + k as i64 } else { 0 };
            format!("c {}", r3(id, "read", id))
        }));
        x.ops.extend((0..100).map(|_| format!("d {}", r3(1, "release", 0))));
        out.push(x);
    }
    let mut x = w("advancing-16".into(), "junco validator advancing_derivatives: 16 optional steps, 16 reads, 1000 decides", vec![advancing_rule(16)], "trace");
    x.ops.extend((0..16).map(|_| format!("c {}", r3(2, "read", 0))));
    x.ops.extend((0..1000).map(|_| format!("d {}", r3(1, "release", 0))));
    out.push(x);
    for wd in [4usize, 8, 12, 16, 32, 64] {
        let mut x = w(format!("residual-w{wd}"), &format!("junco validator stress_growing_residual: window {wd}, {wd} reads, 100 decides"), vec![residual_rule(wd)], "trace");
        x.ops.extend((0..wd).map(|_| format!("c {}", r3(2, "read", 0))));
        x.ops.extend((0..100).map(|_| format!("d {}", r3(1, "release", 0))));
        out.push(x);
    }
    // 16. jpe 04-match-hog (Inter of k (res = c_i)*) and 06-successor-hog ((res in k)* . res = k).
    for k in [256usize, 512, 1024] {
        let mut x = w(format!("match-hog-k{k}"), &format!("jpe 04-match-hog: Inter of {k} stars, 5000 events, 10 decides"), vec![match_hog_rule(k)], "trace");
        x.ops.extend((0..5000).map(|j| format!("c {}", r3(0, "read", (j % k) as i64))));
        x.ops.extend((0..10).map(|_| format!("d {}", r3(0, "edit", 0))));
        out.push(x);
    }
    for k in [128usize, 512] {
        let mut x = w(format!("successor-hog-k{k}"), &format!("jpe 06-successor-hog: {k} classes, 10000 events, 100 warm + 20 cold decides"), vec![successor_rule(k)], "trace");
        x.ops.extend((0..10000).map(|j| format!("c {}", r3(0, "read", (j % k) as i64))));
        x.ops.extend((0..100).map(|_| format!("d {}", r3(0, "edit", 0))));
        x.ops.extend((0..20).map(|_| format!("x {}", r3(0, "edit", 0))));
        out.push(x);
    }
    // 17. jpe 09-latest-audit shapes.rs: rule shapes over a class field, notx, deep nesting.
    let shapes = ["union", "star-union", "concat-star", "intersect-star", "not-star", "intersect-not", "nested-star", "wide-and"];
    let mut sh: Vec<(String, Re)> = shapes.iter().flat_map(|k| [16usize, 256].map(|n| (format!("shape-{k}-k{n}"), shape(k, n)))).collect();
    for k in [8usize, 16, 32] {
        let t = |n: usize| (0..n).map(|c| Re::Test(is("resource", i(c as i64)))).collect::<Vec<_>>();
        sh.push((format!("notx-union-k{k}"), Re::Not(Box::new(Re::Union(t(k))))));
        sh.push((format!("notx-concat-k{k}"), Re::Not(Box::new(Re::Concat(t(k))))));
    }
    for kind in ["union", "concat", "intersect", "not", "star"] {
        let leaf = Re::Test(is("resource", i(0)));
        let e = (0..1000).fold(leaf, |e, _| match kind {
            "union" => Re::Union(vec![e]),
            "concat" => Re::Concat(vec![e]),
            "intersect" => Re::Inter(vec![e]),
            "not" => Re::Not(Box::new(e)),
            _ => Re::Star(Box::new(e)),
        });
        sh.push((format!("deep-{kind}-1000"), e));
    }
    for (name, t) in sh {
        let rule = Rule { mode: Mode::Forbid, head: head3("edit"), tail: t.into() };
        let mut x = w(name.clone(), &format!("jpe shapes {name}: 2000 commits over 300 classes, 100 decides"), vec![rule], "trace");
        x.ops.extend((0..2000).map(|j| format!("c {}", r3(0, "read", (j * 7 % 300) as i64))));
        x.ops.extend((0..100).map(|_| format!("d {}", r3(0, "edit", 0))));
        out.push(x);
    }
    // 18. jpe 05-compile-hog (Inter of k (res = "res_i")*, n rules) and 08-state-cache-hog
    // (Concat of r copies of (res in {res0, res1})*, n rules).
    let res = |k: usize| Re::Test(is("resource", s(&format!("res{k}"))));
    for (k, n) in [(512usize, 1usize), (2048, 1), (2048, 150)] {
        let t = || Re::Inter((0..k).map(|j| Re::Star(Box::new(res(j)))).collect());
        let rules = (0..n).map(|_| Rule { mode: Mode::Forbid, head: head3("edit"), tail: t().into() }).collect();
        let mut x = w(format!("compile-hog-k{k}-n{n}"), &format!("jpe 05-compile-hog: {n} rules, Inter of {k} stars, 1000 commits, 100 decides"), rules, "trace");
        x.ops.extend((0..1000).map(|j| format!("c {}", r3s(0, "read", &format!("res{}", j % k)))));
        x.ops.extend((0..100).map(|_| format!("d {}", r3s(0, "edit", "res0"))));
        out.push(x);
    }
    for (r, n) in [(1usize, 1usize), (20000, 1), (20000, 16)] {
        let t = || Re::Concat((0..r).map(|_| Re::Star(Box::new(Re::Union(vec![res(0), res(1)])))).collect());
        let rules = (0..n).map(|_| Rule { mode: Mode::Forbid, head: head3("edit"), tail: t().into() }).collect();
        let mut x = w(format!("state-cache-r{r}-n{n}"), &format!("jpe 08-state-cache-hog: {n} rules, Concat of {r} (res0|res1)*, 1000 commits, 100 decides"), rules, "trace");
        x.ops.extend((0..1000).map(|j| format!("c {}", r3s(0, "read", &format!("res{}", j % 3)))));
        x.ops.extend((0..100).map(|_| format!("d {}", r3s(0, "edit", "res0"))));
        out.push(x);
    }
    // 19. jpe cliffs.rs: wide union past SUCCESSOR_CAPACITY, conjunctions past GUARD_MAX_ATOMS,
    // and a star that consumes every checked event (junco ran out of graph while deciding).
    let cl = |n: i64| Re::Test(is("resource", i(n)));
    let all3 = |m: Re| Re::Concat(vec![Re::All, m, Re::All]);
    for k in [300usize, 1024] {
        let rule = Rule { mode: Mode::Forbid, head: head3("edit"), tail: all3(Re::Star(Box::new(Re::Union((0..k as i64).map(cl).collect())))).into() };
        let mut x = w(format!("cliff-union-k{k}"), &format!("jpe cliffs union_rule: {k} classes, 4000 commits, 100 decides"), vec![rule], "trace");
        x.ops.extend((0..4000).map(|j| format!("c {}", r3(0, "read", (j % (k + 10)) as i64))));
        x.ops.extend((0..100).map(|_| format!("d {}", r3(0, "edit", 0))));
        out.push(x);
    }
    for n in [9usize, 32] {
        let t = Test::And((0..n as i64).map(|c| is("resource", i(c))).collect());
        let rule = Rule { mode: Mode::Forbid, head: head3("edit"), tail: all3(Re::Test(t)).into() };
        let mut x = w(format!("cliff-conjunct-n{n}"), &format!("jpe cliffs conjunct_rule: And of {n}, 4000 commits, 100 decides"), vec![rule], "trace");
        x.ops.extend((0..4000).map(|j| format!("c {}", r3(0, "read", (j % 40) as i64))));
        x.ops.extend((0..100).map(|_| format!("d {}", r3(0, "edit", 0))));
        out.push(x);
    }
    for wd in [64usize, 1024] {
        let never = Re::Test(Test::And(vec![is("resource", i(-7)), is("resource", i(-8))]));
        let t = all3(Re::Concat(vec![Re::Star(Box::new(Re::Union((0..wd as i64).map(cl).collect()))), never]));
        let rule = Rule { mode: Mode::Forbid, head: head3("edit"), tail: t.into() };
        let mut x = w(format!("cliff-grow-w{wd}"), &format!("jpe cliffs graph_exhaustion: width {wd}, 20000 checks"), vec![rule], "trace");
        x.ops.extend((0..20000).map(|j| format!("k {}", r3(0, "edit", (j % wd) as i64))));
        out.push(x);
    }
    // 20. jpe jtl0/bench/e7 (fixture.rs), the scenarios without position retention.
    for (sc, repeats) in [("append-all", 1), ("append7", 1), ("append1", 1), ("snapshot", 8)] {
        let mut x = w(format!("e7-{sc}"), &format!("jpe E7 {sc}: 280 rounds, deny if one of the newest four own-key events has n=1"), vec![e7_rule()], "trace");
        let ev = |who: i64, wh: i64, n: i64| format!("#n=i:{n},where=i:{wh},who=i:{who}");
        let mut grid: Vec<(i64, i64)> = (100..105).map(|k| (k, 0)).collect();
        grid.extend((5000..5024).map(|k| (k, 0)));
        grid.extend((7000..7008).map(|k| (k, 0)));
        grid.push((102, 1));
        match sc {
            "append7" => grid.retain(|&(who, _)| (100..105).contains(&who) || who == 5000),
            "append1" | "snapshot" => grid.retain(|&(who, _)| who == 5000),
            _ => {}
        }
        for round in 0..280 {
            x.ops.push(format!("c {}", ev(102, 1, 1)));
            for k in 100..105i64 {
                let n = match k {
                    100 | 101 => 1,
                    102 => i64::from(round == 3),
                    103 => i64::from(round % 4 == 0),
                    _ => if round == 2 { 1 } else { -1 },
                };
                if n >= 0 {
                    x.ops.push(format!("c {}", ev(k, 0, n)));
                }
            }
            if (3..=10).contains(&round) {
                x.ops.extend((7000..7008).map(|k| format!("c {}", ev(k, 0, 1))));
            }
            x.ops.extend((9000..9024).map(|k| format!("c {}", ev(k, 0, 0))));
            for &(who, wh) in &grid {
                x.ops.extend((0..repeats).map(|_| format!("d {}", ev(who, wh, 0))));
            }
        }
        out.push(x);
    }
    // 21. jpe cache_ab.rs (VR-37): taint rule; `cliff` sweeps candidate keys across junco's
    // 16-entry history cache over a frozen history; `ab` replays granted checks.
    let taint = || {
        let read = Test::And(vec![eq("principal", "p"), is("action", s("read")), is("resource", i(0))]);
        Rule { mode: Mode::Forbid, head: head3("edit"), tail: Re::Concat(vec![Re::All, Re::Test(read), Re::All]).into() }
    };
    for len in [2000usize, 20000] {
        for keys in [1usize, 16, 17, 24] {
            let mut x = w(format!("cache-cliff-L{len}-k{keys}"), &format!("jpe VR-37 cliff: {len} reads over {keys} keys, {} decides", keys * 201), vec![taint()], "trace");
            x.ops.extend((0..len).map(|j| format!("c {}", r3((j % keys) as i64, "read", 0))));
            x.ops.extend((0..keys * 201).map(|j| format!("d {}", r3((j % keys) as i64, "edit", 1))));
            out.push(x);
        }
    }
    for keys in [1usize, 17] {
        let mut x = w(format!("cache-ab-n8000-k{keys}"), &format!("jpe VR-37 ab: 8000 granted edit checks over {keys} keys"), vec![taint()], "trace");
        x.ops.extend((0..8000).map(|j| format!("k {}", r3((j % keys) as i64, "edit", 0))));
        out.push(x);
    }
    // 22. junco fuzz/benches/dogwood: the dogwood_examples docs workloads expressible in the
    // shared fragment, each trace replayed 256 times with per-copy principals/users and clocks
    // 1e6 s apart. Requests decide, then commit (dogwood records denied requests too); responses
    // commit. A `within` window becomes expiry markers (the event with kind x<kind>, committed once
    // the window has passed) that the leaf's regex must not see after its witness.
    for (name, win, permit, trace) in DOGWOOD {
        let evs: Vec<(u64, &str, BTreeMap<&str, String>)> = trace
            .split("; ")
            .map(|e| {
                let mut f = e.split(' ');
                let (t, v, a, k) = (f.next().unwrap().parse().unwrap(), f.next().unwrap(), f.next().unwrap(), f.next().unwrap());
                let mut m: BTreeMap<_, _> = f.map(|kv| kv.split_once('=').unwrap()).map(|(k, v)| (k, if v.parse::<i64>().is_ok() { format!("i:{v}") } else { format!("s:{v}") })).collect();
                m.extend([("action", format!("s:{a}")), ("kind", format!("s:{k}"))]);
                (t, v, m)
            })
            .collect();
        let expect: String = evs.iter().map(|e| e.1).filter(|v| *v != ".").collect();
        let mut rules = dogwood_rules(name);
        let mut denied: Vec<&str> = evs.iter().filter(|e| e.1 != "." && !permit.split(' ').any(|p| "s:".to_owned() + p == e.2["action"])).map(|e| &e.2["action"][2..]).collect();
        denied.sort();
        denied.dedup();
        rules.extend(denied.iter().map(|a| Rule { mode: Mode::Forbid, head: vec![atom("action", Cmp::Eq, val(*a))], tail: Re::All.into() }));
        let mut x = w(format!("dogwood-{name}"), &format!("junco dogwood_examples {name}: {} events x256, verdicts {expect} per copy", evs.len()), rules, "trace");
        let rec = |m: &BTreeMap<&str, String>| m.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(",");
        let mut live = std::collections::VecDeque::new();
        for c in 0..256u64 {
            for (t, v, m) in &evs {
                let t = t + c * 1_000_000;
                while win > 0 && live.front().is_some_and(|(te, _)| t - te > win) {
                    let (_, mut m): (u64, BTreeMap<&str, String>) = live.pop_front().unwrap();
                    m.insert("kind", m["kind"].replace("s:", "s:x"));
                    x.ops.push(format!("c #{}", rec(&m)));
                }
                let mut m = m.clone();
                for f in ["principal", "user", "cp", "actor"] {
                    m.entry(f).and_modify(|s| *s += &format!("-{c}"));
                }
                if *v != "." {
                    x.ops.push(format!("d #{}", rec(&m)));
                }
                x.ops.push(format!("c #{}", rec(&m)));
                if win > 0 {
                    live.push_back((t, m));
                }
            }
        }
        out.push(x);
    }
    // 23. junco benches/resharp: RE# patterns over one event per byte (haystacks cut to 64 KiB),
    // Require rule on candidate c = -1, 10 decides.
    {
        use rx::*;
        let data = concat!(env!("CARGO_MANIFEST_DIR"), "/../../junco-policy-main/benches/resharp/data/haystacks/");
        let cut = |mut v: Vec<u8>, lines: usize| {
            if lines > 0 {
                let end = v.iter().enumerate().filter(|e| *e.1 == b'\n').nth(lines - 1).map_or(v.len(), |e| e.0);
                v.truncate(end);
            }
            v.truncate(1 << 16);
            v
        };
        let file = |n: &str, lines: usize| cut(std::fs::read(format!("{data}{n}")).unwrap_or_default(), lines);
        let popular: Vec<u8> = {
            let lines = [
                "2021-08-14 request Version/12.4 from https://example.com/path?q=1",
                "user_name-01 committed abcdefabcdefabcdefabcdefabcdefabcdefabcdefabcdefabcdefabcdef01",
                "apple and carrot were 42 items --- separated___by...punctuation",
                "the quick brown fox jumps over 1024 lazy dogs near https://rust-lang.org",
                "", "", "", "42",
                "config value = 3.14159 tag=v2 build#77 status: OK",
                "<b>Bold</b> and <br/> and <> empty tag here",
                "\x1b[31mERROR\x1b[0m: build failed at 1.2.3, retry with 1.4.0",
                "Hello ${name}, your balance is ${amount} USD",
                "run `cargo build --release` then retest the test suite again",
                "set title to \"hello world\" and note to \"a  test\"",
                "see [docs](https://example.com/docs) for  more   details",
                "<script src=\"a.js\"></script> and <SCRIPT>if (a<b) { y = 2; }</SCRIPT>",
                "column deleted_at is nullable but mut_deleted_at and deleted_at_utc are not soft-delete columns",
                "Price is 5.99 and quantity is 3. Also see 12.5kg and end.",
                "<a href=\"x\"   target=\"_blank\" class='y'   data-x=1>",
            ];
            let mut t = String::new();
            let mut k = 0;
            while t.len() < 1 << 16 {
                t.push_str(lines[k % lines.len()]);
                t.push('\n');
                k += 1;
            }
            t.into_bytes()
        };
        let nu = || class((0..=255u8).filter(|b| *b != b'_'));
        let mut ws: Vec<(String, Re, Vec<u8>)> = Vec::new();
        for (n, p) in [
            ("whitespace", r"\s+"), ("digits", r"\d+"), ("dot-star", r".*"), ("html-tag", r"<[^>]+>"),
            ("blank-lines", r"\n{3,}"), ("ansi-escape", r"\x1b\[[0-9;]*m"), ("template-var", r"\$\{([^}]+)\}"),
            ("html-tag-any", r"<[^>]*>"), ("word", r"\w+"), ("dash-run", r"-+"), ("literal-test", "test"),
            ("semver", r"\d+\.\d+\.\d+"), ("digits-class", "[0-9]+"), ("code-span", "`([^`]+)`"),
            ("quoted-string", r#""([^"]+)""#), ("md-link", r"\[([^\]]+)\]\(([^)]+)\)"), ("multi-space", r"\s{2,}"),
            ("uppercase-letter", "[A-Z]"),
        ] {
            ws.push((format!("scan-{n}"), tail(p), popular.clone()));
        }
        let custom = [
            ("script-tag", contains(Re::Concat(vec![plain("(?i)<script[^>]*>"), Re::Not(Box::new(contains(plain("(?i)</script>")))), plain("(?i)</script>")]))),
            ("deleted-at-token", Re::Concat(vec![
                Re::Union(vec![Re::Eps, Re::Concat(vec![Re::All, nu()])]),
                literal(b"deleted_at"),
                Re::Union(vec![Re::Eps, Re::Concat(vec![nu(), Re::All])]),
            ])),
            ("decimal-point", contains(plain(r"\d\.\S"))),
            ("attribute-whitespace", contains(plain(r#"["']\s+[^<>\s]+="#))),
        ];
        for (n, t) in custom {
            ws.push((format!("scan-{n}"), t, popular.clone()));
        }
        for (n, p, s) in [
            ("email", r"^[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}$", "user.name+tag@example.co"),
            ("iso-date", r"^\d{4}-\d{2}-\d{2}$", "2021-08-14"), ("empty-line", "^$", ""),
            ("numeric-line", r"^\d+$", "1234567890"), ("identifier", "^[a-zA-Z_][a-zA-Z0-9_]*$", "some_ident_name123"),
            ("slug", "^[a-zA-Z0-9_-]+$", "some-slug_name-123"),
        ] {
            ws.push((format!("validate-{n}"), tail(p), s.as_bytes().to_vec()));
        }
        ws.push(("validate-password-strength".into(), Re::Inter(vec![
            plain(r"[A-Za-z\d@$!%*?&]{8,}"), contains(plain("[a-z]")), contains(plain("[A-Z]")),
            contains(plain(r"\d")), contains(plain("[@$!%*?&]")),
        ]), b"P@ssw0rd!".to_vec()));
        ws.push(("validate-username-no-symbols-only".into(), Re::Inter(vec![
            Re::Not(Box::new(plain("[-_]*"))), plain("[A-Za-z0-9][A-Za-z0-9_-]{3,20}[A-Za-z0-9]"),
        ]), b"valid123".to_vec()));
        for (n, p, h, lines) in [
            ("literal-hit", "Sherlock Holmes", "en-sampled.txt", 0), ("literal-miss", "ZZZYYYXXX999", "en-sampled.txt", 0),
            ("bounded-repeat-hit", r"\b[0-9A-Za-z_]{12,}\b", "en-sampled.txt", 2500),
            ("alternation-hit", "Sherlock|Holmes|Watson|Irene|Adler", "en-sampled.txt", 0),
            ("word-boundary-hit", r"\b[A-Z][a-z]+\b", "en-sampled.txt", 0),
            ("bounded-repeat", "[A-Za-z]{8,13}", "en-sampled.txt", 5000),
            ("url", "https?://[a-zA-Z0-9./_?&=#%-]+", "rust-src-tools-3b0d4813.txt", 0),
            ("phone", r"(\(?\+?[0-9]*\)?)?[0-9_\- ()]{7,}", "en-sampled.txt", 5000),
            ("dotstar-eq-redos", ".*=.*", "cloud-flare-redos.txt", 0),
        ] {
            ws.push((format!("corpus-{n}"), tail(p), file(h, lines)));
        }
        ws.push(("corpus-lookaround".into(), contains(plain(r"\s[A-Z][a-z]+\s")), file("en-sampled.txt", 0)));
        for (n, t, hay) in ws {
            let head = vec![atom("c", Cmp::Eq, val(-1i64))];
            let rule = Rule { mode: Mode::Require, head, tail: t.into() };
            let mut x = w(format!("resharp-{n}"), &format!("junco resharp {n}: {} byte events, 10 decides", hay.len()), vec![rule], "trace");
            x.ops.extend(hay.iter().map(|b| format!("c #c=i:{b}")));
            x.ops.extend((0..10).map(|_| "d #c=i:-1".to_string()));
            out.push(x);
        }
    }
    // 24. junco benches/agentdojo replay (`--events`): the recorded four-coordinate CaMeL runs
    // (replay-events-4ary; replay-readers-timed-events has identical events), one workload per
    // suite plus all suites x8, each run's principals suffixed with its run index. Contacts
    // decide, then commit (the policy audits); every other event commits.
    let runs = agentdojo_runs(concat!(env!("CARGO_MANIFEST_DIR"), "/../../junco-policy-main/benches/agentdojo/runs/replay-events-4ary"));
    for (suite, reps) in [("banking", 1), ("slack", 1), ("travel", 1), ("workspace", 1), ("all", 8)] {
        let mut x = w(format!("agentdojo-{suite}-x{reps}"), "", agentdojo_rules(), "trace");
        let mut n = 0;
        for (k, ev) in (0..reps).flat_map(|_| runs.iter().filter(|r| suite == "all" || r.0 == suite)).map(|r| &r.1).enumerate() {
            for e in ev.chunks(4) {
                let rec = format!("#action=s:{},handle=i:{},label=s:{},principal=s:{}-{k}", e[2], &e[1][1..], e[3], e[0]);
                if e[2] == "contact" {
                    n += 1;
                    x.ops.push(format!("d {rec}"));
                }
                x.ops.push(format!("c {rec}"));
            }
        }
        x.note = format!("junco agentdojo replay {suite} x{reps}: {} ops, {n} contacts (all recorded deny)", x.ops.len());
        out.push(x);
    }
    out
}

/// junco agentdojo `camel_policy`: two `no_contact_after_read` rules (untrusted->sink, private->peer).
fn agentdojo_rules() -> Vec<Rule> {
    [("untrusted", "sink"), ("private", "peer")]
        .map(|(t, k)| {
            let own = |a: Test| Test::And(vec![eq("principal", "p"), eq("handle", "h"), a, is("label", s(t))]);
            let taint = own(Test::Or(vec![is("action", s("read")), is("action", s("receive"))]));
            let head = vec![atom("principal", Cmp::Eq, var("p")), atom("handle", Cmp::Eq, var("h")), atom("action", Cmp::Eq, val("contact")), atom("label", Cmp::Eq, val(k))];
            let tail = Re::Concat(vec![Re::All, Re::Test(taint), Re::Not(Box::new(Re::ever(own(is("action", s("declassify"))))))]);
            Rule { mode: Mode::Forbid, head, tail: tail.into() }
        })
        .into()
}

/// Recorded runs under `dir` as (suite, flattened `events` strings), in path order.
fn agentdojo_runs(dir: &str) -> Vec<(String, Vec<String>)> {
    let mut paths = vec![std::path::PathBuf::from(dir)];
    let mut files = Vec::new();
    while let Some(p) = paths.pop() {
        if p.is_dir() {
            paths.extend(std::fs::read_dir(&p).expect("agentdojo runs").map(|e| e.unwrap().path()));
        } else if p.extension().is_some_and(|e| e == "json") {
            files.push(p);
        }
    }
    files.sort();
    files
        .iter()
        .map(|f| {
            let text = std::fs::read_to_string(f).expect("agentdojo run");
            let body = &text[text.find("\"events\"").expect("events")..];
            let (mut depth, mut strs, mut cur, mut esc) = (0, Vec::new(), None::<String>, false);
            for ch in body[body.find('[').unwrap()..].chars() {
                match (&mut cur, ch) {
                    (Some(c), _) if esc => (c.push(ch), esc = false).1,
                    (Some(_), '\\') => esc = true,
                    (Some(_), '"') => strs.push(cur.take().unwrap()),
                    (Some(c), _) => c.push(ch),
                    (None, '"') => cur = Some(String::new()),
                    (None, '[') => depth += 1,
                    (None, ']') => {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    _ => {}
                }
            }
            assert!(strs.len() % 4 == 0);
            let suite = f.strip_prefix(dir).unwrap().iter().next().unwrap().to_string_lossy().into_owned();
            (suite, strs)
        })
        .collect()
}

/// Dogwood leaf `Action::"a"::k{fs}` and its expiry marker (kind `x<k>`).
fn dw_leaf(a: &str, k: &str, fs: &[Test]) -> (Test, Test) {
    let at = |k: &str| Test::And([is("action", s(a)), is("kind", s(k))].into_iter().chain(fs.iter().cloned()).collect());
    (at(k), at(&format!("x{k}")))
}
/// `!(stop) since within w phi` over the history: a witness, then no `stop` and no expiry of it.
fn since(stop: &[Test], (phi, x): (Test, Test)) -> Re {
    let stop = Re::Test(Test::Or(stop.iter().cloned().chain([x]).collect()));
    Re::Concat(vec![Re::All, Re::Test(phi), Re::Not(Box::new(Re::Concat(vec![Re::All, stop, Re::All])))])
}
fn formerly(l: (Test, Test)) -> Re {
    since(&[], l)
}
/// `f: _` (field present).
fn has(f: &str) -> Test {
    Test::Or(vec![is(f, s("")), Test::Atom(atom(f, Cmp::Ne, val("")))])
}
fn dogwood_rules(name: &str) -> Vec<Rule> {
    let req = |a: &str, vs: &[&str], tail: Tail| Rule { mode: Mode::Require, head: std::iter::once(atom("action", Cmp::Eq, val(a))).chain(vs.iter().map(|f| atom(f, Cmp::Eq, var(f)))).collect(), tail };
    let (u, d) = (eq("user", "user"), eq("document", "document"));
    let ok = is("o_result", s("true"));
    let login = |k: &str, fs: &[Test]| dw_leaf("Login", k, fs);
    let read = |k: &str| formerly(dw_leaf("Read", k, &[u.clone(), d.clone()]));
    match name {
        "access_not_revoked_since_grant" => {
            let fs = [u.clone(), eq("resource", "resource")];
            vec![req("Access", &["user", "resource"], since(&[dw_leaf("Revoke", "response", &fs).0], dw_leaf("Grant", "response", &fs)).into())]
        }
        // The candidate is never the Login/Heartbeat these need at the current time point.
        "alert_heartbeat_and_login_rate" => vec![req("Alert", &[], Re::Empty.into())],
        "read_heartbeat_since_login_30s" | "read_since_login" => vec![req("Read", &[], Re::Empty.into())],
        // count(...) == n && n > 0 is `formerly`.
        "alert_login_in_last_hour" | "alert_some_login" | "call_temporal_aggregation_macro_count" | "temporal_count_formerly_login" => {
            vec![req("Alert", &["server"], formerly(login("request", &[has("user"), eq("server", "server")])).into())]
        }
        "call_temporal_condition_macro_once" | "write_after_read_formerly" => vec![req("Write", &["user", "document"], read("response").into())],
        "call_temporal_condition_macros_composed" | "temporal_login_then_read" => {
            vec![req("Write", &["user", "document"], Tail::And(vec![formerly(login("response", &[u.clone()])).into(), read("response").into()]))]
        }
        "deny_overrides_sell_not_amzn" => vec![Rule { mode: Mode::Forbid, head: vec![atom("action", Cmp::Eq, val("SellShares")), atom("stock", Cmp::Eq, val("AMZN"))], tail: Re::All.into() }],
        // `callerPrincipal`/`callerResource` (here `actor`) are the injected scope fields: the head binds
        // them, as junco resolves a variable only on the field that binds it.
        "heartbeat_scope_alias" => vec![req("Alert", &["server", "cp", "cr"], formerly(dw_leaf("Heartbeat", "request", &[eq("server", "server"), eq("cp", "cp"), eq("cr", "cr")])).into())],
        "login_attempt_custom_kind" => vec![req("Read", &["user", "actor"], formerly(login("attempt", &[u.clone(), eq("actor", "actor")])).into())],
        "read_after_login" | "read_login_not_logout" => vec![req("Read", &["user"], formerly(login("response", &[u.clone()])).into())],
        "read_after_login_success" => vec![req("Read", &["user"], formerly(login("response", &[u.clone(), ok.clone()])).into())],
        "read_prev_login" => vec![req("Read", &["user"], Re::Concat(vec![Re::All, Re::Test(login("request", &[u.clone()]).0)]).into())],
        "read_prev_login_success" => vec![req("Read", &["user"], Re::Concat(vec![Re::All, Re::Test(login("response", &[u.clone(), ok.clone()]).0)]).into())],
        "submit_after_approval_injection" => vec![req("Submit", &["user"], formerly(dw_leaf("Approve", "request", &[u.clone(), is("status", s("approved"))])).into())],
        // Read is permitted outright: its own request satisfies `once` at the current time point.
        "temporal_once_read_recent" => vec![req("Write", &["user", "document"], read("request").into())],
        "write_after_read" => vec![req("SellShares", &["stock"], formerly(dw_leaf("ApproveSale", "response", &[eq("stock", "stock")])).into())],
        _ => vec![],
    }
}

/// junco fuzz/benches/dogwood examples (name, `within` seconds or 0, permitted actions, trace):
/// `t verdict Action kind field=value..`, verdict A/D for decided requests, `.` for recorded events.
/// Skipped: arithmetic/order comparisons, sums, providers, `like`, a windowed exact count, a head
/// condition other than `==`, and an existential shared by two leaves.
const DOGWOOD: [(&str, u64, &str, &str); 24] = [
    ("access_not_revoked_since_grant", 3600, "Access", "35940 . Grant response principal=alice resource=doc1 user=alice; 36060 A Access request principal=alice resource=doc1 user=alice; 36120 . Revoke response principal=alice resource=doc1 user=alice; 36180 D Access request principal=alice resource=doc1 user=alice"),
    ("alert_heartbeat_and_login_rate", 0, "Alert", "0 D Heartbeat request principal=s1 server=s1; 1 . Heartbeat response principal=s1 server=s1; 2 D Login request principal=alice server=s1 user=alice; 3 . Login response principal=alice server=s1 user=alice; 4 D Login request principal=bob server=s1 user=bob; 5 . Login response principal=bob server=s1 user=bob; 10 D Alert request level=1 principal=s1 server=s1; 11 . Alert response level=1 principal=s1 server=s1; 20 D Login request principal=carol server=s1 user=carol; 21 . Login response principal=carol server=s1 user=carol; 30 D Alert request level=2 principal=s1 server=s1; 31 . Alert response level=2 principal=s1 server=s1"),
    ("alert_login_in_last_hour", 3600, "Alert", "0 D Login request principal=alice server=s1 user=alice; 100 A Alert request level=1 principal=alice server=s1; 200 D Alert request level=2 principal=alice server=s2"),
    ("alert_some_login", 3600, "Alert", "0 D Login request principal=alice server=s1 user=alice; 100 A Alert request level=1 principal=bob server=s1; 200 D Alert request level=2 principal=bob server=s2; 5000 D Alert request level=3 principal=alice server=s1"),
    ("call_temporal_aggregation_macro_count", 3600, "Alert", "0 D Login request principal=alice server=s1 user=alice; 1 . Login response principal=alice server=s1 user=alice; 2 A Alert request level=1 principal=alice server=s1; 3 . Alert response level=1 principal=alice server=s1; 10 A Alert request level=2 principal=alice server=s1; 11 . Alert response level=2 principal=alice server=s1; 20 D Login request principal=bob server=s1 user=bob; 21 . Login response principal=bob server=s1 user=bob; 22 A Alert request level=3 principal=alice server=s1; 23 . Alert response level=3 principal=alice server=s1"),
    ("call_temporal_condition_macro_once", 3600, "Write", "0 D Read request document=doc1 principal=alice user=alice; 1 . Read response document=doc1 o_result=true principal=alice user=alice; 10 A Write request document=doc1 principal=alice user=alice; 20 D Write request document=doc2 principal=alice user=alice"),
    ("call_temporal_condition_macros_composed", 3600, "Write", "0 D Login request principal=alice server=s1 user=alice; 1 . Login response principal=alice server=s1 user=alice; 10 D Read request document=doc1 principal=alice user=alice; 11 . Read response document=doc1 principal=alice user=alice; 20 A Write request document=doc1 principal=alice user=alice; 30 D Write request document=doc2 principal=alice user=alice; 40 D Write request document=doc1 principal=bob user=bob"),
    ("deny_overrides_sell_not_amzn", 0, "SellShares", "0 A SellShares request principal=alice shares=5 stock=MSFT; 100 D SellShares request principal=alice shares=5 stock=AMZN; 200 D GetStockInfo request principal=bob stock=AMZN"),
    ("heartbeat_scope_alias", 3600, "Alert", "0 D Heartbeat request cp=machine-a cr=gw1 gateway=gw1 principal=machine-a server=s1; 100 A Alert request cp=machine-a cr=gw1 gateway=gw1 level=3 principal=machine-a server=s1; 200 D Alert request cp=machine-b cr=gw1 gateway=gw1 level=2 principal=machine-b server=s1"),
    ("login_attempt_custom_kind", 3600, "Read", "0 D Login attempt actor=alice principal=alice server=s1 user=alice; 10 A Read attempt actor=alice document=doc1 principal=alice user=alice; 20 D Read attempt actor=bob document=doc1 principal=bob user=alice"),
    ("permit_read_anyone", 0, "Read", "0 D Login request principal=alice user=alice; 10 A Read request principal=alice user=alice; 20 A Read request principal=bob user=bob"),
    ("read_after_login", 3600, "Read", "0 D Login request principal=alice user=alice; 5 . Login response principal=alice user=alice; 10 A Read request principal=alice user=alice; 7200 D Read request principal=alice user=alice"),
    ("read_after_login_success", 3600, "Read", "0 . Login response o_result=true principal=alice server=s1 user=alice; 100 A Read request document=doc1 principal=alice user=alice; 200 . Login response o_result=false principal=bob server=s1 user=bob; 300 D Read request document=doc2 principal=bob user=bob"),
    ("read_heartbeat_since_login_30s", 0, "Read", "0 D Login request principal=alice server=s1 user=alice; 10 D Heartbeat request principal=alice server=s1 user=alice; 20 D Heartbeat request principal=alice server=s1 user=alice; 30 D Heartbeat request principal=alice server=s1 user=alice; 32 D Read request document=doc1 principal=alice user=alice; 50 D Heartbeat request principal=alice server=s1 user=alice; 52 D Read request document=doc2 principal=alice user=alice"),
    ("read_login_not_logout", 3600, "Read", "0 D Login request principal=alice server=s1 user=alice; 5 . Login response o_result=true principal=alice server=s1 user=alice; 100 A Read request document=doc1 principal=alice user=alice; 4000 D Read request document=doc4 principal=alice user=alice; 4100 D Read request document=doc2 principal=bob user=bob"),
    ("read_prev_login", 0, "Read", "0 D Login request principal=alice user=alice; 100 A Read request document=doc1 principal=alice user=alice; 200 D Read request document=doc2 principal=alice user=alice"),
    ("read_prev_login_success", 0, "Read", "0 D Read request document=doc0 principal=alice user=alice; 5 . Login response o_result=true principal=alice server=s1 user=alice; 7 A Read request document=doc1 principal=alice user=alice; 30 . Login response o_result=false principal=bob server=s1 user=bob; 31 D Read request document=doc2 principal=bob user=bob"),
    ("read_since_login", 0, "Read", "0 D Login request principal=alice server=s1 user=alice; 10 D Login request principal=alice server=s1 user=alice; 12 D Read request document=doc1 principal=alice user=alice; 20 D Read request document=doc1 principal=alice user=alice; 30 D Read request document=doc1 principal=bob user=bob"),
    ("submit_after_approval_injection", 3600, "Submit", "0 D Approve request principal=alice status=approved user=alice; 10 A Submit request principal=alice user=alice; 20 D Submit request principal=bob user=bob; 30 D Approve request principal=carol status=pending user=carol; 40 D Submit request principal=carol user=carol"),
    ("temporal_count_formerly_login", 3600, "Alert", "0 D Login request principal=alice server=s1 user=alice; 100 A Alert request level=1 principal=alice server=s1; 200 D Alert request level=1 principal=bob server=s2"),
    ("temporal_login_then_read", 3600, "Write", "0 D Login request principal=alice server=s1 user=alice; 5 . Login response principal=alice server=s1 user=alice; 10 D Read request document=doc1 principal=alice user=alice; 15 . Read response document=doc1 principal=alice user=alice; 20 A Write request document=doc1 principal=alice user=alice; 30 D Write request document=doc2 principal=alice user=alice; 40 D Write request document=doc1 principal=bob user=bob"),
    ("temporal_once_read_recent", 3600, "Read Write", "0 A Read request document=doc1 principal=alice user=alice; 100 A Write request document=doc1 principal=alice user=alice; 200 D Write request document=doc2 principal=bob user=bob"),
    ("write_after_read", 3600, "SellShares", "0 D ApproveSale request principal=alice shares=5 stock=AMZN; 50 . ApproveSale response o_approved=true principal=alice shares=5 stock=AMZN; 100 A SellShares request principal=alice shares=5 stock=AMZN; 5000 D SellShares request principal=bob shares=5 stock=MSFT"),
    ("write_after_read_formerly", 3600, "Write", "0 D Read request document=doc1 principal=alice user=alice; 5 . Read response document=doc1 o_result=true principal=alice user=alice; 10 A Write request document=doc1 principal=alice user=alice; 20 D Write request document=doc2 principal=alice user=alice; 30 D Write request document=doc1 principal=bob user=bob; 3700 D Write request document=doc1 principal=alice user=alice"),
];

const RELEASE_CASES: [&str; 8] = ["approved", "stale", "self", "wrong-resource", "missing-approval", "missing-edit", "approval-before-edit", "unrelated-edit-after"];
/// junco progress `release_event`: Alice (0) reads document 0; edit at len/3, Bob's (1) approval
/// (a remove) at 2len/3, per case.
fn release_event(case: &str, k: usize, len: usize) -> String {
    let (mut p, mut a, mut r) = (0, "read", 0);
    if k == len / 3 {
        match case {
            "approval-before-edit" => (p, a) = (1, "remove"),
            "missing-edit" => {}
            _ => a = "edit",
        }
    } else if k == 2 * len / 3 {
        match case {
            "approval-before-edit" => a = "edit",
            "missing-approval" => {}
            "self" => a = "remove",
            "wrong-resource" => (p, a, r) = (1, "remove", 1),
            _ => (p, a) = (1, "remove"),
        }
    } else if k == len - 1 {
        match case {
            "stale" => a = "edit",
            "unrelated-edit-after" => (a, r) = ("edit", 1),
            _ => {}
        }
    }
    r3(p, a, r)
}
/// junco progress `release_approval_rule`: All . Edit(r) . NonEdit(r)* . Approval(r, p != actor) . NonEdit(r)*.
fn release_approval_rule() -> Rule {
    let not_edit = || Test::Atom(atom("action", Cmp::Ne, val("edit")));
    let edit = Re::Test(Test::And(vec![eq("resource", "r"), is("action", s("edit"))]));
    let non_edit = || Re::Star(Box::new(Re::Test(Test::Or(vec![ne("resource", "r"), not_edit()]))));
    let approval = Re::Test(Test::And(vec![eq("resource", "r"), is("action", s("remove")), ne("principal", "p")]));
    Rule { mode: Mode::Require, head: head3("release"), tail: Re::Concat(vec![Re::All, edit, non_edit(), approval, non_edit()]).into() }
}
/// junco validator `deeply_nested_*_allow_all_rule`: alternating Union/Inter of (f != absent_i)*.
fn nested_rule(depth: usize, f: &str) -> Rule {
    let leaf = |k: usize| Re::Star(Box::new(Re::Test(Test::Atom(atom(f, Cmp::Ne, val((1i64 << 20) + k as i64))))));
    let t = (1..depth).fold(leaf(0), |t, k| if k % 2 == 1 { Re::Union(vec![t, leaf(k)]) } else { Re::Inter(vec![t, leaf(k)]) });
    Rule { mode: Mode::Require, head: head3("release"), tail: t.into() }
}
/// junco validator `advancing_optional_rule`: (Eps | resource != absent_i) for i < steps.
fn advancing_rule(steps: usize) -> Rule {
    let f = |k: usize| Re::Union(vec![Re::Eps, Re::Test(Test::Atom(atom("resource", Cmp::Ne, val((1i64 << 20) + k as i64))))]);
    Rule { mode: Mode::Require, head: head3("release"), tail: Re::Concat((0..steps).map(f).collect()).into() }
}
/// junco validator `growing_residual_rule`: All . Read . Any^(w+1).
fn residual_rule(w: usize) -> Rule {
    let mut v = vec![Re::All, Re::Test(is("action", s("read")))];
    v.extend((0..=w).map(|_| Re::Test(Test::True)));
    Rule { mode: Mode::Forbid, head: head3("release"), tail: Re::Concat(v).into() }
}
/// jpe shapes.rs `shape`: rule shapes over `k` class constants.
fn shape(kind: &str, k: usize) -> Re {
    let c = |n: i64| Re::Test(is("resource", i(n)));
    let tests = |n: usize| (0..n as i64).map(c).collect::<Vec<_>>();
    let star = |r: Re| Re::Star(Box::new(r));
    let mid = match kind {
        "union" => Re::Union(tests(k)),
        "star-union" => star(Re::Union(tests(k))),
        "concat-star" => Re::Concat((0..k).map(|_| star(Re::Union(tests(2)))).collect()),
        "intersect-star" => Re::Inter((0..k).map(|_| star(Re::Union(tests(2)))).collect()),
        "not-star" => Re::Not(Box::new(star(Re::Union(tests(k))))),
        "intersect-not" => Re::Inter((0..k as i64).map(|n| Re::Not(Box::new(c(n)))).collect()),
        "nested-star" => star(star(Re::Union(tests(k)))),
        _ => Re::Test(Test::Or((0..k).map(|_| Test::And((0..3).map(|n| is("resource", i(n))).collect())).collect())),
    };
    Re::Concat(vec![Re::All, mid, Re::All])
}
/// jpe E7: the candidate binds (who, where); deny if one of the newest four own-key events
/// has n = 1: All . (own and n = 1) . Union over k <= 3 of N* (O N*)^k.
fn e7_rule() -> Rule {
    let own = || Test::And(vec![eq("who", "w"), eq("where", "r")]);
    let o = || Re::Test(own());
    let n = || Re::Star(Box::new(Re::Test(Test::Or(vec![ne("who", "w"), ne("where", "r")]))));
    let tail = (0..4).map(|k| {
        let mut v = vec![n()];
        for _ in 0..k {
            v.extend([o(), n()]);
        }
        Re::Concat(v)
    });
    let hit = Re::Test(Test::And(vec![own(), is("n", i(1))]));
    let head = vec![atom("who", Cmp::Eq, var("w")), atom("where", Cmp::Eq, var("r"))];
    Rule { mode: Mode::Forbid, head, tail: Re::Concat(vec![Re::All, hit, Re::Union(tail.collect())]).into() }
}
/// junco benches/resharp translate.rs: a byte regex as a tail over events `c = byte`, with
/// unanchored edges open (`All`), `^`/`$` closed and `\b` a non-word byte or the end.
mod rx {
    use super::*;
    use regex_syntax::hir::{Class, Hir, HirKind, Look};

    pub fn class(members: impl IntoIterator<Item = u8>) -> Re {
        let mut t = [false; 256];
        members.into_iter().for_each(|b| t[usize::from(b)] = true);
        let at = |c, b: usize| Test::Atom(atom("c", c, val(b as i64)));
        match t.iter().filter(|&&m| m).count() {
            0 => Re::Empty,
            256 => Re::Test(Test::True),
            1..=128 => Re::Test(Test::Or((0..256).filter(|&b| t[b]).map(|b| at(Cmp::Eq, b)).collect())),
            _ => Re::Test(Test::And((0..256).filter(|&b| !t[b]).map(|b| at(Cmp::Ne, b)).collect())),
        }
    }
    pub fn literal(bs: &[u8]) -> Re {
        Re::Concat(bs.iter().map(|&b| class([b])).collect())
    }
    pub fn contains(r: Re) -> Re {
        Re::Concat(vec![Re::All, r, Re::All])
    }
    fn repeat(r: Re, lo: u32, hi: Option<u32>) -> Re {
        let tail = match hi {
            None => Some(Re::Star(Box::new(r.clone()))),
            Some(hi) => {
                let t = (lo..hi).fold(Re::Eps, |t, _| Re::Union(vec![Re::Eps, Re::Concat(vec![r.clone(), t])]));
                (lo < hi).then_some(t)
            }
        };
        Re::Concat((0..lo).map(|_| r.clone()).chain(tail).collect())
    }
    fn emit(h: &Hir) -> Re {
        match h.kind() {
            HirKind::Empty => Re::Eps,
            HirKind::Literal(l) => literal(&l.0),
            HirKind::Class(Class::Bytes(b)) => class(b.ranges().iter().flat_map(|r| r.start()..=r.end())),
            HirKind::Class(Class::Unicode(_)) | HirKind::Look(_) => panic!("unsupported"),
            HirKind::Repetition(r) => repeat(emit(&r.sub), r.min, r.max),
            HirKind::Capture(c) => emit(&c.sub),
            HirKind::Alternation(v) => Re::Union(v.iter().map(emit).collect()),
            HirKind::Concat(v) => Re::Concat(v.iter().map(emit).collect()),
        }
    }
    /// The pattern with its edges: `(left, body, right)`, each edge 0 open, 1 anchored, 2 word.
    fn parse(p: &str) -> (u8, Re, u8) {
        let h = regex_syntax::ParserBuilder::new().utf8(false).unicode(false).build().parse(p).expect(p);
        let mut items = match h.kind() {
            HirKind::Concat(v) => v.as_slice(),
            _ => core::slice::from_ref(&h),
        };
        let edge = |h: Option<&Hir>| match h.map(Hir::kind) {
            Some(HirKind::Look(Look::Start | Look::End)) => 1,
            Some(HirKind::Look(Look::WordAscii)) => 2,
            _ => 0,
        };
        let (l, r) = (edge(items.first()), edge(items.last()));
        if l != 0 {
            items = &items[1..];
        }
        if r != 0 {
            items = &items[..items.len() - 1];
        }
        (l, Re::Concat(items.iter().map(emit).collect()), r)
    }
    pub fn plain(p: &str) -> Re {
        parse(p).1
    }
    pub fn tail(p: &str) -> Re {
        let (l, body, r) = parse(p);
        let nw = || class((0..=255u8).filter(|b| !(b.is_ascii_alphanumeric() || *b == b'_')));
        let side = |e: u8, left: bool| match e {
            0 => Re::All,
            1 => Re::Eps,
            _ if left => Re::Union(vec![Re::Eps, Re::Concat(vec![Re::All, nw()])]),
            _ => Re::Union(vec![Re::Eps, Re::Concat(vec![nw(), Re::All])]),
        };
        Re::Concat(vec![side(l, true), body, side(r, false)])
    }
}

/// jpe 04-match-hog: Inter of k (resource = c_i)*, equivalent to Eps.
fn match_hog_rule(k: usize) -> Rule {
    let v = (0..k).map(|c| Re::Star(Box::new(Re::Test(is("resource", i(c as i64)))))).collect();
    Rule { mode: Mode::Forbid, head: head3("edit"), tail: Re::Inter(v).into() }
}
/// jpe 06-successor-hog: (resource in 0..k)* . resource = k.
fn successor_rule(k: usize) -> Rule {
    let u = Re::Union((0..k).map(|c| Re::Test(is("resource", i(c as i64)))).collect());
    Rule { mode: Mode::Forbid, head: head3("edit"), tail: Re::Concat(vec![Re::Star(Box::new(u)), Re::Test(is("resource", i(k as i64)))]).into() }
}

/// junco fuzz/benches/refunds: a refund needs an approval of its id.
fn refund_stream_rule() -> Rule {
    Rule {
        mode: Mode::Require,
        head: vec![atom("action", Cmp::Eq, val("refund")), atom("refund", Cmp::Eq, var("f"))],
        tail: Re::Concat(vec![Re::All, Re::Test(Test::And(vec![is("action", s("approve")), eq("refund", "f")])), Re::All]).into(),
    }
}
/// junco validator `prior_edit`: release needs an earlier edit by p of r.
fn prior_edit_rule() -> Rule {
    let t = Test::And(vec![eq("principal", "p"), is("action", s("edit")), eq("resource", "r")]);
    Rule { mode: Mode::Require, head: head3("release"), tail: Re::Concat(vec![Re::All, Re::Test(t), Re::All]).into() }
}
/// junco validator deny_duplicate_remove: a resource is removed at most once.
fn dup_remove_rule() -> Rule {
    let t = Test::And(vec![is("action", s("remove")), eq("resource", "r")]);
    Rule {
        mode: Mode::Forbid,
        head: vec![atom("action", Cmp::Eq, val("remove")), atom("resource", Cmp::Eq, var("r"))],
        tail: Re::Concat(vec![Re::All, Re::Test(t), Re::All]).into(),
    }
}
/// junco validator stress_many_rules: an event by a principal that never appears.
fn absent_rule(n: usize) -> Rule {
    Rule { mode: Mode::Forbid, head: head3("edit"), tail: Re::Concat(vec![Re::All, Re::Test(is("principal", i(1_000_000 + n as i64))), Re::All]).into() }
}
/// jpe validation `wide`: All . (resource in 0..w)* . All.
fn wide_rule(w: usize) -> Rule {
    let u = Re::Union((0..w).map(|k| Re::Test(is("resource", i(k as i64)))).collect());
    Rule { mode: Mode::Forbid, head: head3("edit"), tail: Re::Concat(vec![Re::All, Re::Star(Box::new(u)), Re::All]).into() }
}
/// jpe trace intern: the taint rule with string principals.
fn name_rule() -> Rule {
    Rule {
        mode: Mode::Forbid,
        head: head3("edit"),
        tail: Re::ever(Test::And(vec![eq("principal", "p"), is("action", s("read")), is("resource", i(0))])).into(),
    }
}
/// jpe 07-slow-policy: some event touched resource `c`.
fn slow_rule(c: i64) -> Rule {
    Rule { mode: Mode::Forbid, head: head3("edit"), tail: Re::Concat(vec![Re::All, Re::Test(is("resource", i(c))), Re::All]).into() }
}

fn generate(dir: &str, lock_hist: &str) {
    let hist: Vec<String> = std::fs::read_to_string(lock_hist).expect("lock history").lines().map(String::from).collect();
    std::fs::create_dir_all(dir).expect("mkdir");
    for (n, x) in workloads(&hist).into_iter().enumerate() {
        let mut t = format!("; {}\n; engines {}\n", x.note, x.engines);
        for r in &x.rules {
            let src = translate(r).expect("rule in the shared fragment");
            assert_eq!(untranslate(&src).map(|u| translate(&u)), Ok(Ok(src.clone())), "round trip");
            let _ = writeln!(t, "rule {src}");
        }
        if let Some(p) = x.jpack {
            let _ = writeln!(t, "jpack {p}");
        }
        for o in &x.ops {
            t.push_str(o);
            t.push('\n');
        }
        std::fs::write(format!("{dir}/{n:02}-{}.wl", x.name), t).expect("write workload");
    }
}

// ---------------------------------------------------------------- replay

fn run(path: &str) -> Result<(), String> {
    let w = Workload::parse(&std::fs::read_to_string(path).map_err(|e| e.to_string())?)?;
    let rules = w.rules.iter().map(|r| untranslate(r)).collect::<Result<Vec<_>, _>>()?;
    let ops = w
        .ops
        .iter()
        .enumerate()
        .map(|(n, (k, r))| Ok((*k, Event { ts: n as u64 + 1, seq: n as u64 + 1, rec: from_record(r)? })))
        .collect::<Result<Vec<_>, String>>()?;
    let base = proc_kb("VmRSS");
    let t = Instant::now();
    let mut p = Policy::new(BENCH);
    for r in &rules {
        p.rule(r).map_err(|e| format!("rule load: {e:?}"))?;
    }
    let load = t.elapsed().as_nanos();
    let (mut commit, mut decide, mut cold, mut check, mut verdicts) = (vec![], vec![], vec![], vec![], vec![]);
    let letter = |v: Result<Verdict, tldr::Error>| match v {
        Ok(Verdict::Allow) => Ok(b'A'),
        Ok(Verdict::Deny(..)) => Ok(b'D'),
        Ok(Verdict::Uncertified(..)) => Ok(b'U'),
        Err(e) => Err(format!("decide: {e:?}")),
    };
    for (n, (kind, e)) in ops.iter().enumerate() {
        let at = |m: String| format!("{m} at op {n}");
        match kind {
            b'c' => {
                let t = Instant::now();
                let r = p.commit(e);
                commit.push(t.elapsed().as_nanos() as u64);
                r.map_err(|e| at(format!("commit: {e:?}")))?;
            }
            b'd' | b'k' | b'x' => {
                let t = Instant::now();
                let v = p.decide(e);
                let dt = t.elapsed().as_nanos() as u64;
                let v = letter(v)?;
                if *kind == b'x' { cold.push(dt) } else { decide.push(dt) }
                verdicts.push(v);
                if *kind == b'k' {
                    let mut ct = 0;
                    if v == b'A' {
                        let t = Instant::now();
                        let r = p.commit(e);
                        ct = t.elapsed().as_nanos() as u64;
                        commit.push(ct);
                        r.map_err(|e| at(format!("commit: {e:?}")))?;
                    }
                    check.push(dt + ct);
                }
            }
            _ => return Err("bad op".into()),
        }
    }
    let count = |c: u8| verdicts.iter().filter(|v| **v == c).count();
    println!(
        "engine=tldr load_ns={load} rss_base_kb={base} rss_peak_kb={} verdicts={} denies={} errors={} hash={:016x}",
        proc_kb("VmHWM"),
        verdicts.len(),
        count(b'D'),
        count(b'U'),
        fnv(&verdicts)
    );
    for (k, xs) in [("commit", &mut commit), ("decide", &mut decide), ("decide_cold", &mut cold), ("check", &mut check)] {
        if !xs.is_empty() {
            println!("{}", summary(k, xs));
        }
    }
    Ok(())
}

// ---------------------------------------------------------------- report

type Kv = BTreeMap<String, String>;

fn kv(line: &str) -> Kv {
    line.split_whitespace().filter_map(|f| f.split_once('=')).map(|(k, v)| (k.into(), v.into())).collect()
}

fn ns(x: &str) -> String {
    let v: f64 = x.parse().unwrap_or(0.0);
    if v >= 1e6 {
        format!("{:.2}ms", v / 1e6)
    } else if v >= 1e3 {
        format!("{:.1}us", v / 1e3)
    } else {
        format!("{v:.0}ns")
    }
}

fn report(dir: &str) {
    let mut files: Vec<_> = std::fs::read_dir(dir).expect("dir").filter_map(|e| e.ok()).map(|e| e.path()).collect();
    files.sort();
    println!("# tldr vs junco: side-by-side benchmarks\n");
    println!("Generated by `junco-oracle/bench.sh`. Times are per engine call (std::time::Instant, release build), \
ns/us/ms; `med/p99`. `total` = sum of all timed commits + decides (for `validator*`, the single `check` call). \
`rss` = peak RSS (VmHWM) of the process, `+` = growth over RSS after parsing the workload. \
`hash` = FNV of the allow/deny sequence; `=` means identical to tldr.\n");
    println!("**Cost model: the engines do their work at different times.** junco's commit appends the \
event to its history (`History::push`), and its decide evaluates the rules against that history. tldr keeps no \
history: its commit folds the event into bounded per-binding summaries, and its decide reads them. So tldr's \
commit is the more expensive call, about 2× junco's on workloads with many distinct bindings, and its decide \
the cheaper one, especially at p99. Commit-heavy workloads (for example `agentdojo`: ~100k commits to \
1.7k decides) therefore favour junco's `total`, while decide-heavy ones favour tldr. tldr's memory stays \
bounded by its caps whatever the history length; junco's grows with history.\n");
    println!("**History is the harness's job.** junco's retroactive answers (rules added after commits, late events, what-if, rollback) need the history it keeps. A harness that keeps its own log gets the same answers from tldr by replaying it into a fresh `Policy`, or into a `clone` taken as a checkpoint; verdicts are a pure function of rules and events (`tests/replay.rs`). Replay runs at tldr's commit cost, the same O(history) junco pays at decide.\n");
    for wl in files.iter().filter(|p| p.extension().is_some_and(|e| e == "wl")) {
        let stem = wl.file_stem().unwrap().to_string_lossy().to_string();
        let text = std::fs::read_to_string(wl).unwrap_or_default();
        let note = text.lines().next().unwrap_or("").trim_start_matches("; ");
        let engines: Vec<&str> = text.lines().nth(1).unwrap_or("").trim_start_matches("; engines ").split(' ').collect();
        println!("## {stem}\n\n{note}\n");
        println!("| engine | commit med/p99 | decide med/p99 | cold decide med/p99 | check med/p99 | total | load | rss MB (+) | decides (deny) | hash |");
        println!("|---|---|---|---|---|---|---|---|---|---|");
        let mut tldr_hash = None;
        let mut cmds = vec![format!("target/release/bench run target/bench/{stem}.wl")];
        let mut outs = vec![("tldr".to_string(), format!("{dir}/{stem}.tldr.out"))];
        for e in &engines {
            outs.push((format!("junco-{e}"), format!("{dir}/{stem}.junco-{e}.out")));
            cmds.push(format!("target/release/junco-side bench target/bench/{stem}.wl {e}"));
        }
        for (name, out) in outs {
            let lines: Vec<String> = std::fs::read_to_string(&out).unwrap_or_default().lines().map(String::from).collect();
            let head = lines.first().map(|l| kv(l)).unwrap_or_default();
            if let Some(err) = head.get("error") {
                println!("| {name} | skipped: `{}` |||||||||", err.replace('_', " "));
                continue;
            }
            if head.is_empty() {
                println!("| {name} | no output |||||||||");
                continue;
            }
            let ops: BTreeMap<String, Kv> = lines[1..].iter().map(|l| kv(l)).map(|m| (m["op"].clone(), m)).collect();
            let cell = |k: &str| ops.get(k).map_or("-".into(), |m| format!("{}/{}", ns(&m["median"]), ns(&m["p99"])));
            let tot = |k: &str| ops.get(k).map_or(0.0, |m| m["total"].parse::<f64>().unwrap_or(0.0));
            let mut total = tot("commit") + tot("decide") + tot("decide_cold");
            if total == 0.0 {
                total = tot("check");
            }
            let hash = head["hash"].clone();
            let same = match &tldr_hash {
                None => {
                    tldr_hash = Some(hash.clone());
                    "ref".to_string()
                }
                Some(h) if *h == hash => "=".into(),
                Some(_) => "**DIFFERS**".into(),
            };
            let peak: f64 = head["rss_peak_kb"].parse().unwrap_or(0.0);
            let base: f64 = head["rss_base_kb"].parse().unwrap_or(0.0);
            let errs = head.get("errors").filter(|e| *e != "0").map_or(String::new(), |e| format!(" err={e}"));
            println!(
                "| {name} | {} | {} | {} | {} | {} | {} | {:.1} (+{:.1}) | {} ({}){errs} | {same} |",
                cell("commit"),
                cell("decide"),
                cell("decide_cold"),
                cell("check"),
                ns(&total.to_string()),
                ns(&head["load_ns"]),
                peak / 1024.0,
                (peak - base) / 1024.0,
                head["verdicts"],
                head["denies"],
            );
        }
        println!("\n```sh\n{}\n```\n", cmds.join("\n"));
    }
}

/// Replay a workload through tldr and the full-history reference model; report every verdict on
/// which they disagree (an `Uncertified` answer agrees with anything).
fn model_check(path: &str) -> Result<(), String> {
    let w = Workload::parse(&std::fs::read_to_string(path).map_err(|e| e.to_string())?)?;
    let rules = w.rules.iter().map(|r| untranslate(r)).collect::<Result<Vec<_>, _>>()?;
    let mut p = Policy::new(BENCH);
    for r in &rules {
        p.rule(r).map_err(|e| format!("rule load: {e:?}"))?;
    }
    let (mut h, mut n, mut bad, mut unc, mut den) = (Vec::new(), 0usize, 0usize, 0usize, 0usize);
    for (k, (kind, r)) in w.ops.iter().enumerate() {
        let e = Event { ts: k as u64 + 1, seq: k as u64 + 1, rec: from_record(r)? };
        if *kind == b'c' {
            p.commit(&e).map_err(|x| format!("commit {k}: {x:?}"))?;
            h.push(e);
            continue;
        }
        let got = p.decide(&e).map_err(|x| format!("decide {k}: {x:?}"))?;
        // The policy verdict: the first rule that certainly denies; else undecided if any is.
        let mut want = Some(false);
        for r in &rules {
            match model::denies(r, &h, &e) {
                Some(true) => { want = Some(true); break; }
                None => want = None,
                Some(false) => {}
            }
        }
        n += 1;
        let ok = match got {
            Verdict::Allow => want == Some(false),
            Verdict::Deny(..) => { den += 1; want == Some(true) }
            Verdict::Uncertified(..) => { unc += 1; true }
        };
        if !ok {
            bad += 1;
            if bad <= 3 { println!("  MISMATCH op {k}: tldr {got:?}, model {want:?}"); }
        }
        if *kind == b'k' && got == Verdict::Allow {
            p.commit(&e).map_err(|x| format!("commit {k}: {x:?}"))?;
            h.push(e);
        }
    }
    println!("decisions={n} denies={den} uncertified={unc} mismatches={bad} history={}", h.len());
    Ok(())
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(String::as_str) {
        Some("gen") => generate(&a[2], &a[3]),
        Some("run") => {
            if let Err(e) = run(&a[2]) {
                println!("engine=tldr error={}", e.replace(' ', "_"));
            }
        }
        Some("report") => report(&a[2]),
        Some("model") => {
            if let Err(e) = model_check(&a[2]) {
                println!("error={e}");
            }
        }
        _ => eprintln!("usage: bench gen <dir> <lock-history> | run <workload> | report <dir>"),
    }
}
