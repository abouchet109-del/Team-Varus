use vstd::prelude::*;

verus! {

proof fn lemma_double_even(n: nat)
    ensures
        (2 * n) % 2 == 0,
{
}

} // verus!

fn main() {}
