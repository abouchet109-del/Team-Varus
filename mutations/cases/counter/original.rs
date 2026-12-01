use vstd::prelude::*;

verus! {

pub struct Counter {
    pub value: u64,
    pub max: u64,
}

impl Counter {
    pub open spec fn inv(&self) -> bool {
        self.value <= self.max
    }

    pub fn incr(&mut self)
        requires
            old(self).inv(),
            old(self).value < old(self).max,
        ensures
            self.inv(),
            self.value == old(self).value + 1,
            self.max == old(self).max,
    {
        self.value = self.value + 1;
    }
}

} // verus!

fn main() {}
