program Core;

function miss(a : Map Ref bool) : Ref;

procedure probe(h : Heap, base : Ref) {
  assume Heap.allocated(h, base);
  // A tolerated unknown with default maps. With ordinary lookup, the allocation table
  // satisfies liveSet. Manual, both layouts, two-second budget: both configured solvers
  // return unknown with default maps and unsat with --use-array-theory. The
  // --use-array-theory half is pinned in NativeArrayProofBoundary.lean.
  check [liveSet]: exists a : Map Ref bool ::
    a[base] && (miss(a) == Ref.null || a[miss(a)] == Heap.allocated(h, miss(a)));
};
