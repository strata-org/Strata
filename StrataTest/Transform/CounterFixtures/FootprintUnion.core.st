program Core;

// Verified design choice: the concrete footprint value is extensional, so union commutes.
// Pinned decisively in HeapSolverPortfolio.lean.
procedure |check|(inout h : Heap, A : Locs, B : Locs) {
  // Both unions contain exactly the locations that belong to A or B.
  check [commutes]: Locs.union(A,B) == Locs.union(B,A);
};
