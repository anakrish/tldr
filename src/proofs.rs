//! Kani proofs of the lemmas the automaton relies on. `And`/`Or` evaluate, mask and `falsy`
//! their parts independently, so the atom cases carry the lemmas to every test.
use super::*;

fn code() -> Code {
    let (off, w, v): (u8, u8, u16) = (kani::any(), kani::any(), kani::any());
    kani::assume((1..=16).contains(&w) && u32::from(off) + u32::from(w) <= 64);
    kani::assume(u32::from(v) < 1 << w);
    Code { off, w, v, ne: kani::any() }
}

/// Classes enumerate only the bits in `mask`: an atom must not read any other bit.
#[kani::proof]
fn atoms_read_only_their_mask() {
    let t = Test::Atom(code());
    let bits: u64 = kani::any();
    assert_eq!(t.eval(bits), t.eval(bits & t.mask()));
}

/// The wake index's premise: an atom `falsy` calls false (because the event names none of its
/// constants) is false whenever its field holds 0, "none of them".
#[kani::proof]
fn falsy_atoms_are_false_on_none() {
    let c = code();
    let bits: u64 = kani::any();
    let field = bits >> c.off & ((1u64 << c.w) - 1);
    kani::assume(field == 0 && (c.ne || c.v != 0));
    assert!(!Test::Atom(c).eval(bits));
}

/// Class enumeration walks every submask of `mask` exactly once before returning to 0.
#[kani::proof]
#[kani::unwind(17)]
fn submasks_are_enumerated() {
    let mask: u64 = kani::any::<u16>().into();
    kani::assume(mask.count_ones() <= 4);
    let probe: u64 = kani::any::<u64>() & mask;
    let (mut sig, mut seen, mut steps) = (0u64, false, 0u32);
    loop {
        seen |= sig == probe;
        steps += 1;
        sig = sig.wrapping_sub(mask) & mask;
        if sig == 0 || steps > 16 {
            break;
        }
    }
    assert!(seen && steps == 1 << mask.count_ones());
}
