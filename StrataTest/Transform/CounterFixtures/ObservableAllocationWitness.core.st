program Core;

function miss(a : Map Ref bool) : Ref;

procedure probe(h : Heap, base : Ref) {
  assume Heap.allocated(h, base);
  // Unknown-SAFE with default maps. With ordinary lookup, the allocation table satisfies liveSet.
  assert [liveSet]: exists a : Map Ref bool ::
    a[base] && (miss(a) == Ref.null || a[miss(a)] == Heap.allocated(h, miss(a)));
};
