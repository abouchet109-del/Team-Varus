use vstd::prelude::*;

verus! {

fn find(v: &Vec<u64>, k: u64) -> (r: usize)
    ensures
        r <= v.len(),
        r < v.len() ==> v[r as int] == k,
        r == v.len() ==> forall|j: int| 0 <= j < v.len() ==> v[j] != k,
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            forall|j: int| 0 <= j < i ==> v[j] != k,
        decreases v.len() - i,
    {
        if v[i] == k {
            return i;
        }
        i = i + 1;
    }
    i
}

} // verus!

fn main() {}
