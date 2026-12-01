use vstd::prelude::*;

verus! {

spec fn sorted(s: Seq<u64>) -> bool {
    forall|i: int| 0 <= i < s.len() - 1 ==> s[i] <= s[i + 1]
}

fn is_sorted(v: &Vec<u64>) -> (b: bool)
    ensures
        b == sorted(v@),
{
    if v.len() == 0 {
        return true;
    }
    let mut i: usize = 0;
    while i + 1 < v.len()
        invariant
            v.len() >= 1,
            i + 1 <= v.len(),
            forall|j: int| 0 <= j < i ==> v[j] <= v[j + 1],
        decreases v.len() - i,
    {
        if v[i] > v[i + 1] {
            assert(!(v[i as int] <= v[i as int + 1]));
            return false;
        }
        i = i + 1;
    }
    true
}

} // verus!

fn main() {}
