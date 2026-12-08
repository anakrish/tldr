//! junco half of the differential oracle: a line protocol over stdin/stdout.
//!
//! Commands (one reply line each):
//!   rule <id> <sexpr>        compile a translated rule into RulePolicy <id>     -> ok | err <msg>
//!   pack <id> <name> <args>  instantiate a shipped pack constructor as <id>     -> ok | err <msg>
//!   hist <ev>*               replace the history (History::from_events)         -> ok | err <msg>
//!   push <ev>                append one record to the history                   -> ok | err <msg>
//!   ask <id> <ev>*           decide each candidate against the history          -> A|D|E:<msg> ...
//! Events: `#field=s:text,field=i:3` (`#` alone is the empty record).
//! Rule sexprs: `(forbid|require (head (f (c s:x)) (g (v p))) RE)`, RE = empty | all | eps |
//! (test T) | (union RE*) | (concat RE*) | (star RE) | (inter RE*) | (not RE);
//! T = true | false | (eq f PAT) | (ne f PAT) | (and T*) | (or T*); PAT = (c VAL) | (v name).

mod bench;

use std::collections::HashMap;
use std::io::{BufRead, Write};
use std::sync::Arc;

use history_semantics::{PolicyDecision, TraceRule};
use history_store::{History, Store};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Value,
};
use junco_policy::{AgentRule, FlowRule, LockPolicy, RulePolicy, RuleSet};

enum S {
    A(String),
    L(Vec<S>),
}

fn parse(src: &str) -> Result<S, String> {
    let spaced = src.replace('(', " ( ").replace(')', " ) ");
    let toks: Vec<&str> = spaced.split_whitespace().collect();
    let mut i = 0;
    let s = sexpr(&toks, &mut i)?;
    if i != toks.len() {
        return Err("trailing tokens".into());
    }
    Ok(s)
}

fn sexpr(toks: &[&str], i: &mut usize) -> Result<S, String> {
    let t = *toks.get(*i).ok_or("eof")?;
    *i += 1;
    match t {
        "(" => {
            let mut v = Vec::new();
            while *toks.get(*i).ok_or("eof in list")? != ")" {
                v.push(sexpr(toks, i)?);
            }
            *i += 1;
            Ok(S::L(v))
        }
        ")" => Err("unexpected )".into()),
        a => Ok(S::A(a.into())),
    }
}

fn value(a: &str) -> Result<Value, String> {
    match a.split_once(':') {
        Some(("s", s)) => Ok(Value::str(s)),
        Some(("i", i)) => i.parse().map(Value::int).map_err(|e| format!("{e}")),
        _ => Err(format!("bad value {a}")),
    }
}

fn pat(s: &S) -> Result<Pattern, String> {
    match s {
        S::L(v) => match v.as_slice() {
            [S::A(k), S::A(x)] if k == "c" => Ok(Pattern::constant(value(x)?)),
            [S::A(k), S::A(x)] if k == "v" => Ok(Pattern::variable(x.clone())),
            _ => Err("bad pattern".into()),
        },
        S::A(a) => Err(format!("bad pattern {a}")),
    }
}

fn test(s: &S) -> Result<TestExpr, String> {
    match s {
        S::A(a) if a == "true" => Ok(TestExpr::true_test()),
        S::A(a) if a == "false" => Ok(TestExpr::false_test()),
        S::L(v) => match v.as_slice() {
            [S::A(k), S::A(f), p] if k == "eq" || k == "ne" => {
                let c = if k == "eq" { Comparison::Eq } else { Comparison::Neq };
                Ok(TestExpr::atom(c, AtomPattern::new(f.clone(), pat(p)?)))
            }
            [S::A(k), rest @ ..] if k == "and" => Ok(TestExpr::and(rest.iter().map(test).collect::<Result<Vec<_>, _>>()?)),
            [S::A(k), rest @ ..] if k == "or" => Ok(TestExpr::or(rest.iter().map(test).collect::<Result<Vec<_>, _>>()?)),
            _ => Err("bad test".into()),
        },
        S::A(a) => Err(format!("bad test {a}")),
    }
}

fn re(s: &S) -> Result<RegexExpr, String> {
    match s {
        S::A(a) => match a.as_str() {
            "empty" => Ok(RegexExpr::empty()),
            "all" => Ok(RegexExpr::all()),
            "eps" => Ok(RegexExpr::epsilon()),
            _ => Err(format!("bad regex {a}")),
        },
        S::L(v) => {
            let [S::A(k), rest @ ..] = v.as_slice() else { return Err("bad regex".into()) };
            let all = || rest.iter().map(re).collect::<Result<Vec<_>, _>>();
            match (k.as_str(), rest) {
                ("test", [t]) => Ok(RegexExpr::test(test(t)?)),
                ("union", _) => Ok(RegexExpr::union(all()?)),
                ("concat", _) => Ok(RegexExpr::concat(all()?)),
                ("inter", _) => Ok(RegexExpr::intersect(all()?)),
                ("star", [r]) => Ok(RegexExpr::star(re(r)?)),
                ("not", [r]) => Ok(RegexExpr::complement(re(r)?)),
                _ => Err(format!("bad regex {k}")),
            }
        }
    }
}

fn rule(s: &S) -> Result<Rule, String> {
    let S::L(v) = s else { return Err("bad rule".into()) };
    let [S::A(mode), S::L(head), tail] = v.as_slice() else { return Err("bad rule".into()) };
    let mode = match mode.as_str() {
        "forbid" => RuleMode::Forbid,
        "require" => RuleMode::Require,
        m => return Err(format!("bad mode {m}")),
    };
    let mut fields = Vec::new();
    for h in head.iter().skip(1) {
        let S::L(fp) = h else { return Err("bad head".into()) };
        let [S::A(f), p] = fp.as_slice() else { return Err("bad head field".into()) };
        fields.push((f.clone(), pat(p)?));
    }
    Ok(Rule::new(mode, Head::new(fields), re(tail)?))
}

fn record(tok: &str) -> Result<Record, String> {
    let body = tok.strip_prefix('#').ok_or("event must start with #")?;
    let mut fields = Vec::new();
    for kv in body.split(',').filter(|s| !s.is_empty()) {
        let (k, v) = kv.split_once('=').ok_or("bad field")?;
        fields.push((k.to_string(), value(v)?));
    }
    Ok(Record::new(fields))
}

fn records(rest: &str) -> Result<Vec<Record>, String> {
    rest.split_whitespace().map(record).collect()
}

type Decider = Box<dyn Fn(&History, &Record) -> String>;

fn rule_policy(set: impl Into<RuleSet>) -> Decider {
    let p = RulePolicy::new().rule(set);
    Box::new(move |h, c| match p.decide(h, c) {
        None => "A".into(),
        Some(d) if d.failed_precondition.starts_with("policy ") => {
            format!("E:{}", d.failed_precondition.replace(' ', "_"))
        }
        Some(_) => "D".into(),
    })
}

fn strs(a: &str) -> Vec<Value> {
    a.split(',').map(Value::str).collect()
}

fn pack(store: &Arc<Store>, name: &str, args: &[&str]) -> Result<Decider, String> {
    let arg = |i: usize| args.get(i).copied().ok_or_else(|| format!("{name}: missing arg {i}"));
    Ok(match name {
        "agent.no_contact_after_read" => rule_policy(AgentRule::no_contact_after_read(Value::str(arg(0)?), &strs(arg(1)?))),
        "agent.no_network" => rule_policy(AgentRule::no_network(Value::str(arg(0)?))),
        "agent.undeclassifiable" => rule_policy(AgentRule::undeclassifiable(Value::str(arg(0)?))),
        "agent.requires_approval" => rule_policy(AgentRule::requires_approval(Value::str(arg(0)?))),
        "agent.locked_after" => rule_policy(AgentRule::locked_after(Value::str(arg(0)?), Value::str(arg(1)?))),
        "agent.tainted_by_run" => rule_policy(AgentRule::tainted_by_run(&strs(arg(0)?), &strs(arg(1)?))),
        "agent.append_only" => rule_policy(AgentRule::append_only(Value::str(arg(0)?))),
        "agent.deletion_budget" => {
            let n = arg(0)?.parse().map_err(|e| format!("{e}"))?;
            rule_policy(AgentRule::deletion_budget(n, Value::str(arg(1)?)))
        }
        "flow.no_contact_after_read" => rule_policy(FlowRule::no_contact_after_read(Value::str(arg(0)?), &strs(arg(1)?))),
        "flow.no_contact_after_any_read" => {
            rule_policy(FlowRule::no_contact_after_any_read(Value::str(arg(0)?), &strs(arg(1)?)))
        }
        "lock" => {
            let lock = LockPolicy::new(store.clone()).map_err(|e| format!("{e:?}"))?;
            Box::new(move |h, c| match lock.decide(h, c) {
                Ok(PolicyDecision::Grant) => "A".into(),
                Ok(PolicyDecision::Deny { .. }) => "D".into(),
                Err(e) => format!("E:{}", format!("{e:?}").replace(' ', "_")),
            })
        }
        _ => return Err(format!("unknown pack {name}")),
    })
}

fn status(r: Result<(), String>) -> String {
    match r {
        Ok(()) => "ok".into(),
        Err(e) => format!("err {e}"),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("bench") => {
            let engine = args.get(3).map_or("trace", String::as_str);
            if let Err(e) = bench::bench(&args[2], engine) {
                println!("engine=junco-{engine} error={}", e.replace(' ', "_"));
            }
            return;
        }
        Some("genlock") => {
            bench::genlock(args[2].parse().expect("seed"), args[3].parse().expect("len")).expect("genlock");
            return;
        }
        _ => {}
    }
    let store = Arc::new(Store::new(8).expect("store"));
    let mut policies: HashMap<String, Decider> = HashMap::new();
    let mut history = History::new(store.clone()).expect("history");
    let stdin = std::io::stdin();
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    for line in stdin.lock().lines() {
        let line = line.expect("stdin");
        let (cmd, rest) = line.split_once(' ').unwrap_or((line.as_str(), ""));
        let reply = match cmd {
            "rule" => status((|| {
                let (id, src) = rest.split_once(' ').ok_or("rule: missing id")?;
                let r = rule(&parse(src)?)?;
                let set = RuleSet::new(vec![TraceRule::new(r, |_| ("oracle-rule".into(), Vec::new()))]);
                policies.insert(id.to_string(), rule_policy(set));
                Ok(())
            })()),
            "pack" => status((|| {
                let args: Vec<&str> = rest.split_whitespace().collect();
                let [id, name, args @ ..] = args.as_slice() else { return Err("pack: usage".to_string()) };
                policies.insert(id.to_string(), pack(&store, name, args)?);
                Ok(())
            })()),
            "hist" => status(records(rest).and_then(|rs| {
                history = History::from_events(store.clone(), rs).map_err(|e| format!("{e:?}"))?;
                Ok(())
            })),
            "push" => status(record(rest).and_then(|r| history.push(r).map_err(|e| format!("{e:?}")))),
            "ask" => (|| {
                let (id, evs) = rest.split_once(' ').unwrap_or((rest, ""));
                let p = policies.get(id).ok_or(format!("err no policy {id}"))?;
                let cs = records(evs).map_err(|e| format!("err {e}"))?;
                Ok::<_, String>(cs.iter().map(|c| p(&history, c)).collect::<Vec<_>>().join(" "))
            })()
            .unwrap_or_else(|e| e),
            _ => format!("err unknown command {cmd}"),
        };
        writeln!(out, "{reply}").expect("stdout");
        out.flush().expect("stdout");
    }
}
