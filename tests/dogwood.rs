//! Dogwood's own examples that TL;DR can express but junco cannot (order comparisons against
//! constants, native time windows, counting), checked against Dogwood's `expected.out`.
//! Source: junco `fuzz/benches/dogwood/examples/<name>/{policy.dw,trace.log,expected.out}`
//! (Dogwood commit 4ec5e2c, Apache-2.0). Dogwood denies any action no `permit` covers, and
//! records denied requests too; `within` windows are inclusive.
#![allow(clippy::unwrap_used, clippy::indexing_slicing, clippy::panic, clippy::std_instead_of_core, clippy::std_instead_of_alloc, clippy::arithmetic_side_effects, clippy::as_conversions, clippy::cast_possible_truncation, clippy::cast_sign_loss, clippy::cast_possible_wrap)]
use std::collections::BTreeMap;
use tldr::*;

fn is(f: &str, v: &str) -> Test {
    Test::Atom(atom(f, Cmp::Eq, val(v)))
}
/// The field is present (`field: _` / `field: *`): `Ne` is false only on an absent field.
fn has(f: &str) -> Test {
    Test::Atom(atom(f, Cmp::Ne, val(Value::Null)))
}
fn req(action: &str) -> Test {
    Test::And(vec![is("action", action), is("kind", "request")])
}
fn rule(mode: Mode, action: &str, more: Vec<Atom>, tail: Tail) -> Rule {
    let mut head = vec![atom("action", Cmp::Eq, val(action))];
    head.extend(more);
    Rule { mode, head, tail }
}
/// Default deny for an action no permit covers.
fn no_permit(action: &str) -> Rule {
    rule(Mode::Forbid, action, vec![], Re::All.into())
}
fn n(f: &str, c: Cmp, v: i64) -> Atom {
    atom(f, c, val(v))
}

/// `t verdict Action kind field=value ...`: verdict A/D for a decided request, `.` for a
/// recorded event. Every event is recorded after its decision.
fn replay(name: &str, rules: &[Rule], trace: &str) {
    let mut p = Policy::default();
    rules.iter().for_each(|r| p.rule(r).unwrap());
    for (seq, e) in trace.split("; ").enumerate() {
        let mut f = e.split(' ');
        let (t, want, action, kind) = (f.next().unwrap(), f.next().unwrap(), f.next().unwrap(), f.next().unwrap());
        let mut m: BTreeMap<Value, Value> = f
            .map(|kv| kv.split_once('=').unwrap())
            .map(|(k, v)| (Value::from(k), v.parse::<i64>().map_or_else(|_| Value::from(v), Value::from)))
            .collect();
        m.insert(Value::from("action"), Value::from(action));
        m.insert(Value::from("kind"), Value::from(kind));
        let ev = Event { ts: t.parse().unwrap(), seq: seq as u64, rec: Value::from(m) };
        if want != "." {
            let got = match p.decide(&ev).unwrap() {
                Verdict::Allow => "A",
                Verdict::Deny(..) => "D",
                v => panic!("{name} @{t}: {v:?}"),
            };
            assert_eq!(got, want, "{name} @{t}: {e}");
        }
        p.commit(&ev).unwrap();
    }
}

#[test]
fn sell_small_only() {
    // permit SellShares when shares <= 50
    let rules = [rule(Mode::Forbid, "SellShares", vec![n("shares", Cmp::Gt, 50)], Re::All.into())];
    replay("sell_small_only", &rules, "0 A SellShares request shares=50 stock=AMZN; 100 D SellShares request shares=500 stock=MSFT; 200 A SellShares request shares=10 stock=AMZN");
}

#[test]
fn forbid_large_except_amzn() {
    // Only a forbid (shares > 100 unless AMZN): with no permit, every SellShares is denied.
    let forbid = rule(Mode::Forbid, "SellShares", vec![n("shares", Cmp::Gt, 100), atom("stock", Cmp::Ne, val("AMZN"))], Re::All.into());
    replay("forbid_large_except_amzn", &[forbid, no_permit("SellShares")], "0 D SellShares request shares=500 stock=MSFT; 100 D SellShares request shares=500 stock=AMZN; 200 D SellShares request shares=50 stock=MSFT");
}

#[test]
fn sell_threshold_by_stock() {
    // permit when if stock == "AMZN" then shares <= 10 else shares <= 1000
    let rules = [
        rule(Mode::Forbid, "SellShares", vec![atom("stock", Cmp::Eq, val("AMZN")), n("shares", Cmp::Gt, 10)], Re::All.into()),
        rule(Mode::Forbid, "SellShares", vec![atom("stock", Cmp::Ne, val("AMZN")), n("shares", Cmp::Gt, 1000)], Re::All.into()),
    ];
    replay("sell_threshold_by_stock", &rules, "0 A SellShares request shares=5 stock=AMZN; 100 D SellShares request shares=50 stock=AMZN; 200 A SellShares request shares=500 stock=MSFT; 300 D SellShares request shares=5000 stock=MSFT");
}

#[test]
fn sell_shares_temporal_subexpr() {
    // permit when shares > 5 && formerly within 1h SellShares::request{}: the request itself
    // satisfies `formerly` at its own time point, so only the comparison decides.
    let rules = [rule(Mode::Forbid, "SellShares", vec![n("shares", Cmp::Le, 5)], Re::All.into())];
    replay("sell_shares_temporal_subexpr", &rules, "0 A SellShares request shares=10 stock=AMZN; 100 D SellShares request shares=3 stock=AMZN");
}

#[test]
fn get_amzn_stock_info() {
    // permit GetStockInfo when stock == "AMZN"
    let rules = [rule(Mode::Forbid, "GetStockInfo", vec![atom("stock", Cmp::Ne, val("AMZN"))], Re::All.into())];
    replay("get_amzn_stock_info", &rules, "0 A GetStockInfo request stock=AMZN; 100 D GetStockInfo request stock=MSFT");
}

#[test]
fn macro_library_once_is_small() {
    // permit SellShares when shares < 100 && once(1h, ApproveSale::request{stock: context.stock})
    let approved = Test::And(vec![req("ApproveSale"), Test::Atom(atom("stock", Cmp::Eq, var("s")))]);
    let rules = [
        rule(Mode::Forbid, "SellShares", vec![n("shares", Cmp::Ge, 100)], Re::All.into()),
        rule(Mode::Require, "SellShares", vec![atom("stock", Cmp::Eq, var("s"))], Tail::within(approved, 3600)),
        no_permit("ApproveSale"),
    ];
    replay("macro_library_once_is_small", &rules, "0 D ApproveSale request shares=5 stock=AMZN; 100 A SellShares request shares=5 stock=AMZN; 200 D SellShares request shares=500 stock=AMZN; 5000 D SellShares request shares=5 stock=MSFT");
}

/// permit Alert when level >= 2 && formerly within 1h Login::request{user: _, server: context.server}
fn level_and_login() -> Vec<Rule> {
    let login = Test::And(vec![req("Login"), has("user"), Test::Atom(atom("server", Cmp::Eq, var("srv")))]);
    vec![
        rule(Mode::Forbid, "Alert", vec![n("level", Cmp::Lt, 2)], Re::All.into()),
        rule(Mode::Require, "Alert", vec![atom("server", Cmp::Eq, var("srv"))], Tail::within(login, 3600)),
        no_permit("Login"),
    ]
}

#[test]
fn cedar_macro_plus_temporal_leaf() {
    replay("cedar_macro_plus_temporal_leaf", &level_and_login(), "0 D Login request server=s1 user=alice; 10 A Alert request level=3 server=s1; 20 D Alert request level=1 server=s1; 30 D Alert request level=5 server=s2");
}

#[test]
fn call_cedar_macro_with_temporal_leaf() {
    replay("call_cedar_macro_with_temporal_leaf", &level_and_login(), "0 D Login request server=s1 user=alice; 1 . Login response server=s1 user=alice; 2 D Alert request level=1 server=s1; 3 . Alert response level=1 server=s1; 10 A Alert request level=2 server=s1; 11 . Alert response level=2 server=s1; 20 D Login request server=s1 user=bob; 21 . Login response server=s1 user=bob; 22 A Alert request level=3 server=s1; 23 . Alert response level=3 server=s1");
}

#[test]
fn alert_exactly_three_transfers() {
    // permit Alert when (count of time points with a Transfer request within 1h) == 3:
    // at least 3 and not at least 4. The last Alert needs the window inclusive (3700 - 100 = 3600).
    let transfer = Test::And(vec![req("Transfer"), has("amount")]);
    let within = |n| Tail::Count { n, test: transfer.clone(), reset: Test::False, within: Some(3600) };
    let three = Tail::And(vec![within(3), Tail::Not(Box::new(within(4)))]);
    let rules = [rule(Mode::Require, "Alert", vec![], three), no_permit("Transfer")];
    replay("alert_exactly_three_transfers", &rules, "0 D Transfer request amount=5 user=alice; 100 D Transfer request amount=42 user=bob; 200 D Alert request level=1 server=s1; 300 D Transfer request amount=9 user=carol; 400 A Alert request level=1 server=s1; 500 D Transfer request amount=1 user=dave; 600 D Alert request level=2 server=s2; 3700 A Alert request level=1 server=s1");
}
