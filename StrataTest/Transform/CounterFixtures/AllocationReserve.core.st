program Core;

// Admitted: full, useLastFree and stillRoom below compare the unallocated reserve with
// finite footprints. Each claim is true in every run, or holds vacuously there, only
// because a heap keeps infinitely many free references, which Core does not assume: no
// label is certified on either layout (ConcreteHeap.lean).

// An ordinary entry can allocate and reach a failure in this same file; ConcreteHeap.lean
// verifies an inline copy of it end to end, and both solvers find that counterexample.
procedure ordinary(inout h : Heap, t : Tag, out r : Ref) {
  call Heap.new(inout h, t, out r);
  check [ordinaryReachable]: false;
};

// A heap with only Ref.null unallocated would have no fresh reference of any tag.
procedure full(h : Heap)
spec { requires [onlyNullLeft]: Locs.unallocated(h) == Locs.object(Ref.null); }
{
  check [entryReachable]: false;
};

// Even one free non-null reference of the requested tag is too few at entry.
procedure useLastFree(inout h : Heap, t : Tag, last : Ref, out r : Ref)
spec {
  requires [nonNull]: last != Ref.null;
  requires [sameTag]: Ref.tag(last) == t;
  requires [lastSlot]: Locs.unallocated(h) == Locs.union(Locs.object(Ref.null), Locs.object(last));
}
{
  call Heap.new(inout h, t, out r);
  check [oneFreeThenNew]: false;
};

// From an ordinary entry, allocating one reference leaves others available.
procedure stillRoom(inout h : Heap, t : Tag, out r : Ref) {
  call Heap.new(inout h, t, out r);
  check [anotherFree]: Locs.unallocated(h) != Locs.object(Ref.null);
};
