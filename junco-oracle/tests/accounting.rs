//! `Policy::bytes` against the bytes really allocated, per kind of policy: the estimate must be an
//! upper bound, and not a loose one (a loose bound refuses policies that would fit). One test per
//! binary, so no other thread allocates while it counts.
#![allow(
    clippy::unwrap_used,
    clippy::std_instead_of_core,
    clippy::std_instead_of_alloc,
    clippy::arithmetic_side_effects,
    clippy::cast_precision_loss,
    clippy::as_conversions
)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicIsize, Ordering::Relaxed};
use tldr::*;

struct Counting;
static LIVE: AtomicIsize = AtomicIsize::new(0);
/// What glibc's malloc really takes for `n` bytes: an 8-byte header, 16-byte granules, 32 at least.
fn chunk(n: usize) -> isize {
    (n.saturating_add(8).div_ceil(16).saturating_mul(16)).max(32) as isize
}
// SAFETY: forwards to `System`, only counting sizes.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        LIVE.fetch_add(chunk(l.size()), Relaxed);
        // SAFETY: the caller's contract, unchanged.
        unsafe { System.alloc(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        LIVE.fetch_sub(chunk(l.size()), Relaxed);
        // SAFETY: the caller's contract, unchanged.
        unsafe { System.dealloc(p, l) }
    }
}
#[global_allocator]
static A: Counting = Counting;

fn ev(ts: u64, j: &str) -> Event {
    Event { ts, seq: ts, rec: Value::from_json_str(j).unwrap() }
}
fn is(f: &str, c: Cmp, o: Op) -> Test {
    Test::Atom(atom(f, c, o))
}
fn me() -> Test {
    is("u", Cmp::Eq, var("u"))
}
fn keyed(tail: Tail) -> Rule {
    Rule { mode: Mode::Forbid, head: vec![atom("u", Cmp::Eq, var("u"))], tail }
}

/// Live bytes held by the policy `make` builds, and the policy's own estimate.
fn measure(make: impl FnOnce() -> Policy) -> (usize, usize) {
    let base = LIVE.load(Relaxed);
    let p = make();
    let real = usize::try_from(LIVE.load(Relaxed) - base).unwrap_or(0);
    let est = p.bytes();
    drop(p);
    (real, est)
}

#[test]
fn the_estimate_bounds_real_bytes_tightly() {
    let big = Caps { keys: 1 << 20, bytes: 1 << 30, rules: 1 << 12, leaves: 64, ..Caps::default() };
    let commit = |p: &mut Policy, n: u64, key: &dyn Fn(u64) -> String| {
        for i in 0..n {
            p.commit(&ev(i, &format!(r#"{{"u":{},"x":1}}"#, key(i)))).unwrap();
        }
    };
    let shapes: Vec<(&str, Box<dyn FnOnce() -> Policy>)> = vec![
        ("64 rules, distinct summaries", Box::new(move || {
            let mut p = Policy::new(big);
            for i in 0..64u64 {
                p.rule(&keyed(Re::ever(Test::And(vec![me(), is("a", Cmp::Eq, val(i))])).into())).unwrap();
            }
            p.commit(&ev(0, "{}")).unwrap();
            p
        })),
        ("64 rules, distinct summaries of 8 atoms", Box::new(move || {
            let mut p = Policy::new(big);
            for i in 0..64u64 {
                let t = (0..8).map(|j| is(&format!("a{j}"), Cmp::Eq, val(i))).chain([me()]);
                p.rule(&keyed(Re::ever(Test::And(t.collect())).into())).unwrap();
            }
            p.commit(&ev(0, "{}")).unwrap();
            p
        })),
        ("64 rules, one summary", Box::new(move || {
            let mut p = Policy::new(big);
            for i in 0..64u64 {
                let mut r = keyed(Re::ever(me()).into());
                r.head.push(atom("t", Cmp::Ne, val(i)));
                p.rule(&r).unwrap();
            }
            p.commit(&ev(0, "{}")).unwrap();
            p
        })),
        ("counter n=1024, 10k keys, 1 event each", Box::new(move || {
            let mut p = Policy::new(big);
            p.rule(&keyed(Tail::Count { n: 1024, test: me(), reset: Test::False, within: Some(1 << 40) })).unwrap();
            commit(&mut p, 10_000, &|i| i.to_string());
            p
        })),
        ("16 counters n=1, 5k keys", Box::new(move || {
            let mut p = Policy::new(big);
            let c = |w: u64| Tail::Count { n: 1, test: me(), reset: Test::False, within: Some((1 << 40) + w) };
            p.rule(&keyed(Tail::And((0..16).map(c).collect()))).unwrap();
            commit(&mut p, 5_000, &|i| i.to_string());
            p
        })),
        ("regular part, 10k keys", Box::new(move || {
            let mut p = Policy::new(big);
            p.rule(&keyed(Re::ever(Test::And(vec![me(), is("x", Cmp::Eq, val(1u64))])).into())).unwrap();
            commit(&mut p, 10_000, &|i| i.to_string());
            p
        })),
        ("counter n=8, 1k keys, 20 events each", Box::new(move || {
            let mut p = Policy::new(big);
            p.rule(&keyed(Tail::Count { n: 8, test: me(), reset: Test::False, within: None })).unwrap();
            commit(&mut p, 20_000, &|i| (i % 1000).to_string());
            p
        })),
        ("two variables, 5k keys", Box::new(move || {
            let mut p = Policy::new(big);
            let both = Test::And(vec![me(), is("t", Cmp::Eq, var("t"))]);
            let head = vec![atom("u", Cmp::Eq, var("u")), atom("t", Cmp::Eq, var("t"))];
            p.rule(&Rule { mode: Mode::Forbid, head, tail: Tail::Count { n: 4, test: both, reset: Test::False, within: None } }).unwrap();
            for i in 0..5_000u64 {
                p.commit(&ev(i, &format!(r#"{{"u":{},"t":{}}}"#, i % 100, i / 100))).unwrap();
            }
            p
        })),
        ("regular part, 100k commits over 1k keys", Box::new(move || {
            let mut p = Policy::new(big);
            let r = Re::Concat(vec![Re::All, Re::Test(Test::And(vec![me(), is("x", Cmp::Eq, val(1u64))])), Re::Test(me())]);
            p.rule(&keyed(r.into())).unwrap();
            for i in 0..100_000u64 {
                p.commit(&ev(i, &format!(r#"{{"u":{},"x":{}}}"#, i % 1000, i % 3))).unwrap();
            }
            p
        })),
        ("1 KiB string keys, 2k keys", Box::new(move || {
            let mut p = Policy::new(big);
            p.rule(&keyed(Tail::Count { n: 1, test: me(), reset: Test::False, within: None })).unwrap();
            commit(&mut p, 2_000, &|i| format!("\"{}{i}\"", "k".repeat(1024)));
            p
        })),
    ];
    let mut bad = Vec::new();
    for (name, make) in shapes {
        let (real, est) = measure(make);
        println!("{name}: real {real} estimate {est} ratio {:.2}", est as f64 / real.max(1) as f64);
        if est < real || est as f64 > 1.3 * real as f64 {
            bad.push(name);
        }
    }
    assert!(bad.is_empty(), "estimate not within 1.0-1.3x of real: {bad:?}");
}
