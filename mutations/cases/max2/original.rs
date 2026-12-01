use vstd::prelude::*;

verus! {

fn max2(a: u64, b: u64) -> (r: u64)
    ensures
        r >= a,
        r >= b,
        r == a || r == b,
{
    if a >= b {
        a
    } else {
        b
    }
}

} // verus!

fn main() {}
