//! Shared tldr <-> junco plumbing: the rule translator (tldr `Rule` -> junco sexpr), its inverse
//! (sexpr -> tldr `Rule`, used by the benchmark to load rules from a workload file), the record
//! wire form, and the benchmark's workload/stats helpers. Differential tests live in `tests/`.

use std::fmt::Write as _;

use tldr::{Atom, Cmp, Mode, Op, Re, Rule, Tail, Test, Value};

// ---------------------------------------------------------------- record wire form

/// tldr record -> junco record (wire form `#f=s:x,g=i:3`): regorus String -> junco `Str`,
/// integral Number -> junco `Int`. Anything else has no junco counterpart.
pub fn to_record(v: &Value) -> String {
    let Value::Object(fields) = v else { panic!("event record must be an object") };
    let fs: Vec<String> = fields
        .iter()
        .map(|(k, v)| format!("{}={}", k.as_string().expect("string field names"), to_jvalue(v)))
        .collect();
    format!("#{}", fs.join(","))
}

pub fn to_jvalue(v: &Value) -> String {
    match v {
        Value::String(s) => format!("s:{s}"),
        Value::Number(_) => format!("i:{}", v.as_i64().expect("integral number")),
        other => panic!("no junco counterpart for {other:?}"),
    }
}

/// Inverse of [`to_jvalue`].
pub fn from_jvalue(a: &str) -> Result<Value, String> {
    match a.split_once(':') {
        Some(("s", s)) => Ok(Value::from(s)),
        Some(("i", i)) => i.parse::<i64>().map(Value::from).map_err(|e| format!("{e}")),
        _ => Err(format!("bad value {a}")),
    }
}

/// Inverse of [`to_record`].
pub fn from_record(tok: &str) -> Result<Value, String> {
    let body = tok.strip_prefix('#').ok_or("event must start with #")?;
    let mut m = std::collections::BTreeMap::new();
    for kv in body.split(',').filter(|s| !s.is_empty()) {
        let (k, v) = kv.split_once('=').ok_or("bad field")?;
        m.insert(Value::from(k), from_jvalue(v)?);
    }
    Ok(Value::from(m))
}

// ---------------------------------------------------------------- translator
// tldr Rule -> junco Rule, as the sexpr junco-side maps 1:1 onto history_syntax constructors:
// Mode -> RuleMode, head Eq atoms -> Head patterns, Re -> RegexExpr, Test -> TestExpr,
// Cmp::{Eq,Ne} -> Comparison::{Eq,Neq}, Op::{Const,Var} -> Pattern::{constant,variable}.

fn field_of(path: &[Value]) -> Result<String, String> {
    match path {
        [Value::String(s)] => Ok(s.to_string()),
        _ => Err(format!("nested path {path:?}")),
    }
}

fn pattern(op: &Op) -> String {
    match op {
        Op::Const(c) => format!("(c {})", to_jvalue(c)),
        Op::Var(x) => format!("(v {x})"),
    }
}

fn list<T>(k: &str, xs: &[T], f: impl Fn(&T) -> Result<String, String>) -> Result<String, String> {
    let parts = xs.iter().map(f).collect::<Result<Vec<_>, _>>()?;
    Ok(format!("({k} {})", parts.join(" ")))
}

fn tr_test(t: &Test) -> Result<String, String> {
    Ok(match t {
        Test::True => "true".into(),
        Test::False => "false".into(),
        Test::Atom(a) => {
            let c = match a.cmp {
                Cmp::Eq => "eq",
                Cmp::Ne => "ne",
                c => return Err(format!("relational atom {c:?}")),
            };
            format!("({c} {} {})", field_of(&a.path)?, pattern(&a.op))
        }
        Test::And(ts) => list("and", ts, tr_test)?,
        Test::Or(ts) => list("or", ts, tr_test)?,
    })
}

fn tr_re(r: &Re) -> Result<String, String> {
    Ok(match r {
        Re::Empty => "empty".into(),
        Re::All => "all".into(),
        Re::Eps => "eps".into(),
        Re::Test(t) => format!("(test {})", tr_test(t)?),
        Re::Union(rs) => list("union", rs, tr_re)?,
        Re::Concat(rs) => list("concat", rs, tr_re)?,
        Re::Star(r) => format!("(star {})", tr_re(r)?),
        Re::Inter(rs) => list("inter", rs, tr_re)?,
        Re::Not(r) => format!("(not {})", tr_re(r)?),
    })
}

/// Boolean connectives over purely regular tails are language operations.
fn tr_tail(t: &Tail) -> Result<String, String> {
    Ok(match t {
        Tail::Re(r) => tr_re(r)?,
        Tail::And(ts) => list("inter", ts, tr_tail)?,
        Tail::Or(ts) => list("union", ts, tr_tail)?,
        Tail::Not(t) => format!("(not {})", tr_tail(t)?),
        Tail::Count { .. } => return Err("counter tail".into()),
    })
}

/// tldr rule (shared fragment) -> junco rule (sexpr).
pub fn translate(r: &Rule) -> Result<String, String> {
    let mut head = String::from("(head");
    for a in &r.head {
        if a.cmp != Cmp::Eq {
            return Err(format!("head atom {:?}", a.cmp));
        }
        let _ = write!(head, " ({} {})", field_of(&a.path)?, pattern(&a.op));
    }
    head.push(')');
    let mode = match r.mode {
        Mode::Forbid => "forbid",
        Mode::Require => "require",
    };
    Ok(format!("({mode} {head} {})", tr_tail(&r.tail)?))
}

// ---------------------------------------------------------------- sexpr -> tldr (inverse)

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

fn un_pat(s: &S) -> Result<Op, String> {
    match s {
        S::L(v) => match v.as_slice() {
            [S::A(k), S::A(x)] if k == "c" => Ok(Op::Const(from_jvalue(x)?)),
            [S::A(k), S::A(x)] if k == "v" => Ok(Op::Var(x.as_str().into())),
            _ => Err("bad pattern".into()),
        },
        S::A(a) => Err(format!("bad pattern {a}")),
    }
}

fn un_test(s: &S) -> Result<Test, String> {
    let all = |rest: &[S]| rest.iter().map(un_test).collect::<Result<Vec<_>, _>>();
    match s {
        S::A(a) if a == "true" => Ok(Test::True),
        S::A(a) if a == "false" => Ok(Test::False),
        S::L(v) => match v.as_slice() {
            [S::A(k), S::A(f), p] if k == "eq" || k == "ne" => {
                let cmp = if k == "eq" { Cmp::Eq } else { Cmp::Ne };
                Ok(Test::Atom(tldr::atom(f, cmp, un_pat(p)?)))
            }
            [S::A(k), rest @ ..] if k == "and" => Ok(Test::And(all(rest)?)),
            [S::A(k), rest @ ..] if k == "or" => Ok(Test::Or(all(rest)?)),
            _ => Err("bad test".into()),
        },
        S::A(a) => Err(format!("bad test {a}")),
    }
}

fn un_re(s: &S) -> Result<Re, String> {
    match s {
        S::A(a) => match a.as_str() {
            "empty" => Ok(Re::Empty),
            "all" => Ok(Re::All),
            "eps" => Ok(Re::Eps),
            _ => Err(format!("bad regex {a}")),
        },
        S::L(v) => {
            let [S::A(k), rest @ ..] = v.as_slice() else { return Err("bad regex".into()) };
            let all = || rest.iter().map(un_re).collect::<Result<Vec<_>, _>>();
            match (k.as_str(), rest) {
                ("test", [t]) => Ok(Re::Test(un_test(t)?)),
                ("union", _) => Ok(Re::Union(all()?)),
                ("concat", _) => Ok(Re::Concat(all()?)),
                ("inter", _) => Ok(Re::Inter(all()?)),
                ("star", [r]) => Ok(Re::Star(Box::new(un_re(r)?))),
                ("not", [r]) => Ok(Re::Not(Box::new(un_re(r)?))),
                _ => Err(format!("bad regex {k}")),
            }
        }
    }
}

/// junco sexpr -> tldr rule (tails come back as a single `Tail::Re`).
pub fn untranslate(src: &str) -> Result<Rule, String> {
    let s = parse(src)?;
    let S::L(v) = &s else { return Err("bad rule".into()) };
    let [S::A(mode), S::L(head), tail] = v.as_slice() else { return Err("bad rule".into()) };
    let mode = match mode.as_str() {
        "forbid" => Mode::Forbid,
        "require" => Mode::Require,
        m => return Err(format!("bad mode {m}")),
    };
    let mut atoms: Vec<Atom> = Vec::new();
    for h in head.iter().skip(1) {
        let S::L(fp) = h else { return Err("bad head".into()) };
        let [S::A(f), p] = fp.as_slice() else { return Err("bad head field".into()) };
        atoms.push(tldr::atom(f, Cmp::Eq, un_pat(p)?));
    }
    Ok(Rule { mode, head: atoms, tail: Tail::Re(un_re(tail)?) })
}

// ---------------------------------------------------------------- benchmark helpers

/// One workload file: `rule <sexpr>` lines (tldr, and junco unless `jpack` is given),
/// optional `jpack <spec>` (junco runs a shipped pack instead), `; comment`, then ops
/// `<kind> <record>`: c = commit, d = decide, k = decide then commit if allowed,
/// x = cold decide (junco: on a never-seen clone of the history; tldr: plain decide).
#[derive(Default)]
pub struct Workload {
    pub rules: Vec<String>,
    pub jpack: Option<String>,
    pub ops: Vec<(u8, String)>,
}

impl Workload {
    pub fn parse(text: &str) -> Result<Self, String> {
        let mut w = Self::default();
        for line in text.lines() {
            if line.is_empty() || line.starts_with(';') {
                continue;
            }
            let (cmd, rest) = line.split_once(' ').unwrap_or((line, ""));
            match cmd {
                "rule" => w.rules.push(rest.to_string()),
                "jpack" => w.jpack = Some(rest.to_string()),
                "c" | "d" | "k" | "x" => w.ops.push((cmd.as_bytes()[0], rest.to_string())),
                _ => return Err(format!("bad line {line}")),
            }
        }
        Ok(w)
    }
}

/// `op=<kind> n= median= p90= p99= max= total=` (nanoseconds).
pub fn summary(kind: &str, xs: &mut [u64]) -> String {
    if xs.is_empty() {
        return format!("op={kind} n=0");
    }
    xs.sort_unstable();
    let q = |p: f64| xs[((xs.len() as f64 - 1.0) * p).round() as usize];
    let total: u64 = xs.iter().sum();
    format!(
        "op={kind} n={} median={} p90={} p99={} max={} total={total}",
        xs.len(),
        q(0.5),
        q(0.9),
        q(0.99),
        xs[xs.len() - 1]
    )
}

/// A `/proc/self/status` field in kB (VmHWM = peak RSS, VmRSS = current).
pub fn proc_kb(field: &str) -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with(field))
                .and_then(|l| l.split_whitespace().nth(1).and_then(|n| n.parse().ok()))
        })
        .unwrap_or(0)
}

/// FNV-1a over the verdict letters.
pub fn fnv(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, b| (h ^ u64::from(*b)).wrapping_mul(0x0100_0000_01b3))
}

// ---------------------------------------------------------------- pack ports shared with benches

fn is(f: &str, x: &'static str) -> Test {
    Test::Atom(tldr::atom(f, Cmp::Eq, tldr::val(x)))
}
fn bound(f: &str, x: &str, c: Cmp) -> Test {
    Test::Atom(tldr::atom(f, c, tldr::var(x)))
}
fn any(xs: &[&'static str], f: &str) -> Test {
    Test::Or(xs.iter().map(|x| is(f, x)).collect())
}
/// junco `since`: all . setter . complement(ever(reset)).
fn since(set: Test, reset: Test) -> Re {
    Re::Concat(vec![Re::All, Re::Test(set), Re::Not(Box::new(Re::ever(reset)))])
}

/// tldr port of junco's `LockPolicy` (src/policy/lock), checked by `tests/packs.rs`.
pub fn lock_rules() -> Vec<Rule> {
    let p_is = || bound("principal", "p", Cmp::Eq);
    let r_is = || bound("resource", "r", Cmp::Eq);
    let acts = |xs: &[&'static str]| any(xs, "action");
    let last_foreign = |setter: &'static str, changes: Test| {
        since(
            Test::And(vec![r_is(), is("action", setter), bound("principal", "p", Cmp::Ne)]),
            Test::And(vec![r_is(), Test::Or(vec![p_is(), bound("principal", "p", Cmp::Ne)]), changes]),
        )
    };
    let owned = last_foreign("edit", acts(&["edit", "release", "remove"]));
    let read = last_foreign("read", acts(&["read", "remove"]));
    let stale = last_foreign(
        "edit",
        Test::Or(vec![acts(&["edit", "remove"]), Test::And(vec![is("action", "read"), p_is()])]),
    );
    let head = |a: &'static str| {
        use tldr::{atom, val, var};
        vec![atom("action", Cmp::Eq, val(a)), atom("principal", Cmp::Eq, var("p")), atom("resource", Cmp::Eq, var("r"))]
    };
    let forbid = |head: Vec<Atom>, tail: Re| Rule { mode: Mode::Forbid, head, tail: tail.into() };
    vec![
        forbid(head("edit"), owned.clone()),
        forbid(head("release"), owned.clone()),
        forbid(head("remove"), owned),
        forbid(head("edit"), stale.clone()),
        forbid(head("remove"), stale),
        forbid(head("edit"), read.clone()),
        forbid(head("remove"), read),
    ]
}
