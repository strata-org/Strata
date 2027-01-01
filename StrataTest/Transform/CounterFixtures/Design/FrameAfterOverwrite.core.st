program Core;

const C.f : Field int;

// In a heap that logs writes, an empty frame can require identical histories.
// Writing 1 directly and writing 2 then 1 leave the same value but different logs.
// The concrete heap stores values, not histories: [absorb] is pinned to verify on both layouts.
procedure absorb(h : Heap, o : Ref)
{
  check [absorb]: Heap.onlyModifies(Heap.write(h, o, C.f, 1),
    Heap.write(Heap.write(h, o, C.f, 2), o, C.f, 1), Locs.none());
};

// A write may preserve which cells are unallocated while changing the identity of that
// footprint. Concretely a write leaves allocation untouched: [u_eq] is pinned to verify
// on both layouts.
procedure u(h : Heap, o : Ref)
{
  check [u_eq]: Locs.unallocated(Heap.write(h, o, C.f, 1)) == Locs.unallocated(h);
};
