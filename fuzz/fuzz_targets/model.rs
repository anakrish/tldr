//! Coverage-guided differential fuzzing: the fuzzer's bytes choose the rules, the caps and the
//! event stream (through the same generators as `tests/reference.rs`), and every verdict is
//! checked against the full-history model. Any disagreement panics.
#![no_main]
use libfuzzer_sys::fuzz_target;
use tldr::Caps;

#[path = "../../tests/model/mod.rs"]
mod model;
use model::*;

/// Fuzzer bytes as choices: big-endian, as many bytes as `n` needs; zeros once exhausted.
struct Bytes<'a>(&'a [u8]);
impl Pick for Bytes<'_> {
    fn below(&mut self, n: u64) -> u64 {
        let (mut x, mut span) = (0u64, 1u64);
        while span < n {
            let (b, rest) = self.0.split_first().map_or((0, &[][..]), |(b, r)| (*b, r));
            self.0 = rest;
            x = x.wrapping_mul(256) | u64::from(b);
            span = span.saturating_mul(256);
        }
        x % n
    }
}

fuzz_target!(|data: &[u8]| {
    let mut g = Bytes(data);
    let caps = match g.below(3) {
        0 => Caps::default(),
        // Tight caps: refusals and Uncertified, never a wrong answer.
        1 => Caps {
            keys: 1 + g.below(12) as usize,
            states: 2 + g.below(64) as usize,
            count: 1 + g.below(4) as usize,
            depth: 64,
            leaves: 1 + g.below(16) as usize,
            rules: 1 + g.below(64) as usize,
            bytes: 1 << (10 + g.below(10)),
        },
        // Tiny state caps only: lazily built automata.
        _ => Caps { states: 2 + g.below(40) as usize, ..Caps::default() },
    };
    let check = g.below(2) == 1;
    let mut rules: Vec<_> = (0..1 + g.below(3)).map(|_| rand_rule(&mut g)).collect();
    if g.below(3) == 0 {
        let packs = packs();
        rules.push(packs[g.below(packs.len() as u64) as usize].clone());
    }
    let len = 1 + g.below(24);
    stream(&mut g, rules, len, caps, check, &mut [0; 7], "fuzz");
});
