program Core;

// An ordinary entry can allocate and reach a failure in this same file.
procedure ordinary(inout h : Heap, t : Tag, out r : Ref) {
  call Heap.new(inout h, t, out r);
  assert [ordinaryReachable]: false;
};

// A heap with only Ref.null unallocated would have no fresh reference of any tag.
procedure full(h : Heap)
spec { requires [onlyNullLeft]: Locs.unallocated(h) == Locs.object(Ref.null); }
{
  assert [entryReachable]: false;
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
  assert [oneFreeThenNew]: false;
};

// From an ordinary entry, allocating one reference leaves others available.
procedure stillRoom(inout h : Heap, t : Tag, out r : Ref) {
  call Heap.new(inout h, t, out r);
  assert [anotherFree]: Locs.unallocated(h) != Locs.object(Ref.null);
};
