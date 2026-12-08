//! Shared harness: event model, tldr -> junco translator, and decision comparison.
//!
//! junco conventions (pinned from junco-policy-main, history-syntax / history-semantics / src/policy):
//! * Missing fields: an atom on a field the record lacks is false for BOTH `Eq` and `Neq`
//!   (`policy/mod.rs::since` negates the reset language, not its atoms, for this reason).
//!   tldr agrees ("a missing field makes every atom on it false").
//! * Heads: junco heads are only `field = constant` / `field = variable` patterns (no `Ne`, no
//!   relational). A candidate lacking a head field, or with a different constant, does not fire
//!   the rule (`rules.rs::could_fire`). Heads without variables are global rules: one tail over
//!   the whole history. Duplicate head fields or a variable reused on two head fields are not
//!   filtered out and go to the compiler (error => deny); tldr accepts them, so generators avoid it.
//! * Types: each field of a junco `Store` has ONE type (string or int), fixed at first use. A
//!   record or rule constant of the other type is an error, which `RulePolicy` turns into a
//!   *deny* ("policy failed: field .. holds string values, got int"). tldr instead treats a
//!   cross-type `Eq` as false (`Ne` true). Generators keep every field single-typed.
//! * Modes: `RuleMode::Forbid` denies when the committed history (candidate excluded) is in the
//!   tail language, `Require` when it is outside it. tldr `Mode::{Forbid,Require}` are identical.
//! * Tail variables must be bound by the head (tldr: `Error::Unbound`; junco: compile error).
//! * Store capacity: at most `MAX_ARITY` = 8 distinct field names per store.
#![allow(dead_code)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::OnceLock;

use tldr::{Caps, Event, Policy, Rule, Value, Verdict};

// ---------------------------------------------------------------- events

#[derive(Clone, Debug, PartialEq)]
pub enum V {
    S(&'static str),
    I(i64),
}
pub type Ev = Vec<(&'static str, V)>;

pub fn rec(e: &Ev) -> Value {
    let mut m = BTreeMap::new();
    for (k, v) in e {
        let v = match v {
            V::S(s) => Value::from(*s),
            V::I(i) => Value::from(*i),
        };
        m.insert(Value::from(*k), v);
    }
    Value::from(m)
}

pub fn event(e: &Ev, i: u64) -> Event {
    Event { ts: i, seq: i, rec: rec(e) }
}

pub fn show(e: &Ev) -> String {
    let fields: Vec<String> = e
        .iter()
        .map(|(k, v)| match v {
            V::S(s) => format!("{k}:{s}"),
            V::I(i) => format!("{k}:{i}"),
        })
        .collect();
    format!("{{{}}}", fields.join(","))
}

pub fn show_all(h: &[Ev]) -> String {
    h.iter().map(show).collect::<Vec<_>>().join(" ")
}

pub use junco_oracle::{to_record, translate};

// ---------------------------------------------------------------- junco process

#[derive(Clone, Debug, PartialEq)]
pub enum JV {
    Allow,
    Deny,
    /// Compile/type/history failure (junco's RulePolicy reports these as denials).
    Error(String),
}

/// One junco-side process: owns one Store, one current History and named policies.
pub struct Junco {
    _child: Child,
    tx: ChildStdin,
    rx: BufReader<ChildStdout>,
}

fn junco_side_binary() -> PathBuf {
    static BIN: OnceLock<PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let target = std::env::var_os("CARGO_TARGET_DIR").map_or_else(|| root.join("target"), PathBuf::from);
        let ok = Command::new(env!("CARGO"))
            .args(["build", "--release", "--quiet", "--manifest-path"])
            .arg(root.join("junco-side/Cargo.toml"))
            .env("CARGO_TARGET_DIR", &target)
            .status()
            .expect("cargo build junco-side");
        assert!(ok.success(), "junco-side failed to build");
        target.join("release/junco-side")
    })
    .clone()
}

impl Junco {
    pub fn spawn() -> Self {
        let mut child = Command::new(junco_side_binary())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("spawn junco-side");
        let tx = child.stdin.take().expect("stdin");
        let rx = BufReader::new(child.stdout.take().expect("stdout"));
        Self { _child: child, tx, rx }
    }

    fn call(&mut self, line: &str) -> String {
        writeln!(self.tx, "{line}").expect("junco-side write");
        self.tx.flush().expect("junco-side flush");
        let mut out = String::new();
        self.rx.read_line(&mut out).expect("junco-side read");
        assert!(!out.is_empty(), "junco-side died on: {line}");
        out.trim_end().to_string()
    }

    fn ok(&mut self, line: &str) -> Result<(), String> {
        match self.call(line).as_str() {
            "ok" => Ok(()),
            e => Err(e.to_string()),
        }
    }

    /// Compiles a translated tldr rule as policy `id`.
    pub fn rule(&mut self, id: &str, r: &Rule) -> Result<(), String> {
        let src = translate(r)?;
        self.ok(&format!("rule {id} {src}"))
    }

    /// Instantiates a shipped junco pack constructor as policy `id`.
    pub fn pack(&mut self, id: &str, spec: &str) -> Result<(), String> {
        self.ok(&format!("pack {id} {spec}"))
    }

    pub fn hist(&mut self, h: &[Ev]) -> Result<(), String> {
        let evs: Vec<String> = h.iter().map(|e| to_record(&rec(e))).collect();
        self.ok(&format!("hist {}", evs.join(" ")))
    }

    pub fn push(&mut self, e: &Event) -> Result<(), String> {
        self.ok(&format!("push {}", to_record(&e.rec)))
    }

    pub fn ask(&mut self, id: &str, cands: &[Event]) -> Vec<JV> {
        let evs: Vec<String> = cands.iter().map(|e| to_record(&e.rec)).collect();
        let reply = self.call(&format!("ask {id} {}", evs.join(" ")));
        let out: Vec<JV> = reply
            .split(' ')
            .map(|r| match r {
                "A" => JV::Allow,
                "D" => JV::Deny,
                e => JV::Error(e.to_string()),
            })
            .collect();
        assert_eq!(out.len(), cands.len(), "junco-side: {reply}");
        out
    }
}

/// The single place tldr rules are loaded.
pub fn tldr(rules: &[Rule], caps: Caps) -> Result<Policy, tldr::Error> {
    #[allow(unused_mut)]
    let mut p = Policy::new(caps);
    for r in rules {
        p.rule(r)?; // (pre-change API: `p = p.rule(r)?;`)
    }
    Ok(p)
}

// ---------------------------------------------------------------- comparison

#[derive(Default)]
pub struct Stats {
    pub decisions: usize,
    pub denials: usize,
    pub mismatches: usize,
    pub uncertified: usize,
    pub junco_errors: usize,
    pub skipped: usize,
    pub repros: Vec<String>,
}

impl Stats {
    /// `small_caps`: tldr may answer `Uncertified`, which is then not compared.
    pub fn compare(&mut self, t: Verdict, j: &JV, small_caps: bool, repro: impl FnOnce() -> String) {
        self.decisions += 1;
        let bad = match (t, j) {
            (_, JV::Error(_)) => {
                self.junco_errors += 1;
                true
            }
            (Verdict::Uncertified(..), _) => {
                self.uncertified += 1;
                !small_caps
            }
            (Verdict::Allow, JV::Allow) => false,
            (Verdict::Deny(..), JV::Deny) => {
                self.denials += 1;
                false
            }
            _ => true,
        };
        if bad {
            self.mismatches += 1;
            if self.repros.len() < 3 {
                self.repros.push(format!("{}\n    tldr={t:?} junco={j:?}", repro()));
            }
        }
    }

    pub fn add(&mut self, o: &Stats) {
        self.decisions += o.decisions;
        self.denials += o.denials;
        self.mismatches += o.mismatches;
        self.uncertified += o.uncertified;
        self.junco_errors += o.junco_errors;
        self.skipped += o.skipped;
    }

    pub fn print(&self, name: &str) {
        println!(
            "{name:<34} decisions={:>7} denials={:>7} mismatches={} uncertified={} junco_errors={} skipped={}",
            self.decisions, self.denials, self.mismatches, self.uncertified, self.junco_errors, self.skipped
        );
        for r in &self.repros {
            println!("  REPRO {r}");
        }
    }
}

pub fn histories(alphabet: &[Ev], max_len: usize) -> impl Iterator<Item = Vec<Ev>> + '_ {
    (0..=max_len).flat_map(move |len| {
        let n = alphabet.len().pow(len as u32);
        (0..n).map(move |mut i| {
            (0..len)
                .map(|_| {
                    let e = alphabet[i % alphabet.len()].clone();
                    i /= alphabet.len();
                    e
                })
                .collect()
        })
    })
}

/// Commits `history` to both engines, then compares every candidate.
pub fn check_history(
    rules: &[Rule],
    junco: &mut Junco,
    id: &str,
    history: &[Ev],
    candidates: &[Ev],
    stats: &mut Stats,
) {
    let mut p = tldr(rules, Caps::default()).expect("tldr rule");
    for (i, e) in history.iter().enumerate() {
        p.commit(&event(e, i as u64 + 1)).expect("tldr commit");
    }
    junco.hist(history).expect("junco history");
    let now = history.len() as u64 + 1;
    let cands: Vec<Event> = candidates.iter().map(|c| event(c, now)).collect();
    let js = junco.ask(id, &cands);
    for ((c, ev), j) in candidates.iter().zip(&cands).zip(&js) {
        let t = p.decide(ev).expect("tldr decide");
        stats.compare(t, j, false, || format!("history=[{}] candidate={}", show_all(history), show(c)));
    }
}

/// Decides every stream event against its prefix, then commits it to both engines.
/// Returns false when tldr refused a commit (key cap), which ends the comparison.
pub fn check_stream(
    p: &mut Policy,
    junco: &mut Junco,
    id: &str,
    stream: &[Ev],
    small_caps: bool,
    stats: &mut Stats,
    describe: &dyn Fn() -> String,
) -> bool {
    junco.hist(&[]).expect("junco history");
    for (i, e) in stream.iter().enumerate() {
        let ev = event(e, i as u64 + 1);
        let t = p.decide(&ev).expect("tldr decide");
        let j = junco.ask(id, std::slice::from_ref(&ev)).remove(0);
        stats.compare(t, &j, small_caps, || {
            let mut s = describe();
            let _ = write!(s, "\n    history=[{}] candidate={}", show_all(&stream[..i]), show(e));
            s
        });
        if p.commit(&ev).is_err() {
            stats.skipped += 1;
            return false;
        }
        junco.push(&ev).expect("junco push");
    }
    true
}

// ---------------------------------------------------------------- randomness

pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    pub fn chance(&mut self, num: usize, den: usize) -> bool {
        self.below(den) < num
    }
    pub fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[self.below(xs.len())]
    }
}

/// A random record over `domains`; each field is dropped with probability `missing`/100.
pub fn random_event(rng: &mut Rng, domains: &[(&'static str, Vec<V>)], missing: usize) -> Ev {
    let mut e = Vec::new();
    for (f, vs) in domains {
        if !rng.chance(missing, 100) {
            e.push((*f, rng.pick(vs).clone()));
        }
    }
    e
}
